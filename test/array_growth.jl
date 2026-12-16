# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test
using VJL

@testset "growth thresholds on the pinned Julia allocator" begin
    for T in (Nothing, Bool, UInt8, UInt16, UInt32, UInt64, UInt128, String, Vector{Int64},
              Union{Nothing,UInt16}, Tuple{UInt8,UInt64}, NTuple{3,UInt8}, NTuple{7,UInt8},
              NTuple{3,UInt64}, NTuple{17,UInt128})
        stride = max(1, Base.elsize(Vector{T}) + Base.isbitsunion(T))
        allocation = (typemax(Int)-2) ÷ stride
        backing = (typemax(Int)-1) ÷ stride
        @test VJL.array_count_limit(T) == allocation
        @test VJL.array_count_limit(T, typemax(Int)-1) == backing
        empty_limit = VJL.growth_limit(allocation, :empty_push)
        capacity = Int128(0)
        while capacity < empty_limit
            @test VJL.overallocation_count(capacity) == Base.overallocation(capacity)
            capacity = max(capacity+1, Base.overallocation(capacity))
            @test capacity ≤ allocation
        end
        @test empty_limit == min(capacity, typemax(Int) ÷ 5)
        @test 5*Int128(empty_limit+1) > typemax(Int) || Base.overallocation(capacity) > allocation
        for layout in (:contiguous, :unknown)
            limit = VJL.growth_limit(allocation, layout)
            function fits(n::Int128)
                required = layout === :contiguous ? n : n + 5*n÷4
                return 5*n ≤ typemax(Int) && required ≤ allocation && Base.overallocation(required-1) ≤ allocation
            end
            @test fits(Int128(limit))
            @test !fits(Int128(limit)+1)
        end
    end
end

@testset "native growth with retained capacity and a moved header" begin
    paths = Set{Symbol}()
    for n in (3, 10, 64), trim in (0, n÷2, n-1), added in (0, 1, n)
        a = collect(1:n)
        foreach(_ -> popfirst!(a), 1:trim)
        memory = a.ref.mem
        capacity = length(memory)
        offset = Base.memoryrefoffset(a.ref)-1
        newlength = length(a) + added
        required = offset + newlength
        path, newoffset, newcapacity = if required ≤ capacity
            (:reuse, offset, capacity)
        elseif offset > 5*newlength÷4
            (:recenter, newlength÷8, capacity)
        else
            (:allocate, offset, max(Base.overallocation(capacity), required))
        end
        push!(paths, path)
        before, tail = copy(a), collect(1:added)
        append!(a, tail)
        @test a == [before; tail]
        @test Base.memoryrefoffset(a.ref)-1 == newoffset
        @test length(a.ref.mem) == newcapacity
        @test (a.ref.mem === memory) == (path !== :allocate)
    end
    @test paths == Set((:reuse, :recenter, :allocate))
end

@testset "growth guards at the generated call site" begin
    mod = VJL.load_program(joinpath(@__DIR__, "conformance", "vector_growth.jl"))
    ctx = VJL.Context(mod)
    for (f, args) in Base.invokelatest(getglobal, mod, :CASES)
        Base.invokelatest(VJL.function_id!, ctx, Tuple{typeof(f), map(typeof, args)...})
    end
    function limits(name, tag)
        f = Base.invokelatest(getglobal, mod, name)
        return Set(e.operation.parameters for ((signature, _, _, _, _), e) in ctx.selections
                   if signature.parameters[1] === typeof(f) && e.operation isa VJL.PrimOp && e.operation.tag === tag)
    end
    alloc = VJL.array_count_limit(Int64)
    empty = VJL.growth_limit(alloc, :empty_push)
    bulk = VJL.growth_limit(alloc, :contiguous)
    unknown = VJL.growth_limit(alloc, :unknown)
    @test limits(:grow_from_argument!, :vecPush) == Set([(unknown,)])
    @test limits(:grow_before_call, :vecPush) == Set([(empty,)])
    @test limits(:grow_after_call, :vecPush) == Set([(unknown,)])
    @test limits(:grow_after_storing, :vecPush) == Set([(unknown,), (empty,)])
    capture = Base.invokelatest(getglobal, mod, :grow_after_dispatch)
    pushes = sort([(stmt, e.operation.parameters) for ((sig, stmt, _, _, _), e) in ctx.selections
                   if sig.parameters[1] === typeof(capture) && e.operation isa VJL.PrimOp && e.operation.tag === :vecPush])
    @test last.(pushes) == [(empty,), (unknown,)]
    @test limits(:grow_with_bulk, :vecPush) == Set([(bulk,)])
    @test limits(:grow_with_bulk, :vecAppend) == Set([(bulk, bulk)])
    @test limits(:append_nested_to_self, :vecAppend) == Set([(unknown, typemax(Int)-VJL.array_count_limit(Vector{Int64}, typemax(Int)-1))])
    method = Base.invokelatest(getglobal, mod, :grow_at_width!)
    for T in (Nothing, Bool, UInt8, UInt16, UInt32, UInt64, UInt128, String, Vector{Int64},
              NTuple{3,UInt8}, NTuple{7,UInt8}, Tuple{UInt8,UInt64}, NTuple{3,UInt64}, NTuple{17,UInt128})
        signature = Tuple{typeof(method),Vector{T},Vector{T}}
        Base.invokelatest(VJL.function_id!, ctx, signature)
        params = only(e.operation.parameters for ((sig, _, _, _, _), e) in ctx.selections
                      if sig === signature && e.operation isa VJL.PrimOp && e.operation.tag === :vecAppend)
        limit, delta = Int128.(params)
        stride = max(1, Base.elsize(Vector{T}) + Base.isbitsunion(T))
        maxCount = (typemax(Int)-2) ÷ stride
        backing = (typemax(Int)-1) ÷ stride
        @test backing + delta == typemax(Int)
        @test 5*limit ≤ typemax(Int)
        required = limit + 5*limit÷4
        @test required ≤ maxCount
        @test Base.overallocation(required-1) ≤ maxCount
    end
end
