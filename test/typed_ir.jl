# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test
using VJL

const ROOT = normpath(joinpath(@__DIR__, ".."))

@testset "Julia's paths through a constructor and an optional check" begin
    fields = VJL.load_program(joinpath(@__DIR__, "rejected", "OmittedBitsField.jl"))
    @test Base.invokelatest(fields.reading_available, [12], 1)
    @test !Base.invokelatest(fields.reading_available, [12], 2)

    checks = VJL.load_program(joinpath(@__DIR__, "rejected", "BoundscheckConversion.jl"))
    @test Base.invokelatest(checks.checked_byte, 127) == 127
    @test_throws InexactError Base.invokelatest(checks.checked_byte, 128)
    @test Base.invokelatest(checks.accepts_unchecked, 128)
end

@testset "resolved Julia control flow and source sites" begin
    _, ctx = VJL.compile_file(joinpath(ROOT, "examples", "basics", "Catch.jl"))
    instructions = [node.instruction for fn in ctx.fns for node in fn.code]
    @test any(i -> i isa VJL.Jump{VJL.ProgramCounter}, instructions)
    @test any(i -> i isa VJL.Enter{VJL.ProgramCounter}, instructions)
    @test any(i -> i isa VJL.Leave, instructions)
    @test any(i -> i isa VJL.Raise && i.exception isa VJL.PrimOp, instructions)
    @test any(i -> i isa VJL.Raise && i.exception == "ArgumentError", instructions)
    for fn in ctx.fns
        for node in fn.code
            i = node.instruction
            if i isa Union{VJL.Jump,VJL.Enter}
                @test 0 ≤ i.target.index ≤ length(fn.code)
            end
            if node.source !== nothing && node.source.stmt > 0
                @test 1 ≤ node.source.stmt ≤ length(fn.ci.code)
            end
        end
        for cut in fn.cuts
            node = fn.code[cut.pc+1]
            @test node.instruction isa VJL.Cut
            @test node.instruction.keep == cut.keep
            @test node.source.stmt == cut.stmt
            @test node.source.line > 0
        end
    end
    f = only(filter(f -> f.name == "get_or", ctx.fns))
    site = only(stmt for ((sig, stmt, _, _, _), sel) in ctx.selections
                if sig === f.sig && sel.operation isa VJL.PrimOp && sel.operation.tag === :vecGet)
    selected = [node.instruction for node in f.code if node.source !== nothing && node.source.stmt == site]
    @test any(i -> i isa VJL.SetVariable && i.rhs isa VJL.PrimRhs && i.rhs.operation.tag === :guardIndex, selected)
    @test any(i -> i isa VJL.Raise && i.exception isa VJL.PrimOp && i.exception.tag === :vecGet, selected)
end

@testset "variables, literal values, and allocation bounds" begin
    contexts = [VJL.compile_file(joinpath(ROOT, "test", "tactics", file))[2] for file in ("VectorGrowth.jl", "ArrayLayout.jl")]
    bindings = [node.instruction.rhs for ctx in contexts for fn in ctx.fns for node in fn.code if node.instruction isa VJL.SetVariable]
    @test any(r -> r isa VJL.PrimRhs && r.operation.tag === :vecPush, bindings)
    @test any(r -> r isa VJL.PrimRhs && any(a -> a isa VJL.Variable, r.operands), bindings)
    @test any(r -> r isa VJL.PrimRhs && any(a -> a isa VJL.Literal{VJL.ArrayCountBound}, r.operands), bindings)
    @test VJL.render_operand(VJL.Literal(".var 3")) == ".const (.str ([46, 118, 97, 114, 32, 51] : Vjl.Str))"
    @test VJL.render_operand(VJL.Variable(3)) == ".var 3"
    @test_throws MethodError VJL.ReturnValue(".var 3")
end

@testset "builtin expansions refer to the instructions emitted at their Julia statement" begin
    fixture = joinpath(@__DIR__, "conformance", "builtin_expansions.jl")
    _, ctx = VJL.compile_file(fixture)
    kinds = Set{VJL.BuiltinLowering}()
    for ((signature, statement, _, _, _), selection) in ctx.selections
        e = selection.operation
        e isa VJL.BuiltinExpansion || continue
        push!(kinds, e.kind)
        f = ctx.fns[e.caller+1]
        @test f.sig === signature
        @test e.statement == statement
        nodes = f.code[e.first.index+1:e.after.index]
        @test all(n -> n.source.stmt == statement, nodes)
        output = f.code[e.after.index+1]
        @test output.source.stmt == statement
        @test output.instruction isa VJL.SetVariable
        @test output.instruction === e.output
        rhs = e.output.rhs
        if e.kind == VJL.SelectValue
            branch, yes, jump, no = [n.instruction for n in nodes]
            @test branch isa VJL.Jump{VJL.ProgramCounter} && branch.cond !== nothing
            @test branch.target.index == e.after.index - 1
            @test jump isa VJL.Jump{VJL.ProgramCounter} && jump.cond === nothing
            @test jump.target == e.after
            @test yes.target == no.target == rhs.operand.index
        elseif e.kind == VJL.BooleanXor
            @test only(nodes).instruction.rhs.operation.tag == :boolEq
            @test rhs.operation.tag == :not
        elseif e.kind == VJL.SplatCall
            @test [n.instruction.rhs.operation.tag for n in nodes] == [:field, :field]
            if f.sig.parameters[1] === typeof(ctx.mod.add_reading!)
                @test rhs.operation.tag == :vecPush
                @test rhs.operation.parameters == (VJL.growth_limit(VJL.array_count_limit(Int64), :unknown),)
            else
                @test rhs isa VJL.CallRhs
            end
        elseif e.kind == VJL.AssertTuple
            @test any(n -> n.instruction isa VJL.Raise && n.instruction.exception == "TypeError", nodes)
        end
    end
    @test kinds == Set(instances(VJL.BuiltinLowering))
    report = read(`$(joinpath(ROOT, "bin", "vjl")) primitives $fixture`, String)
    @test occursin(r"^builtin\tifelse\tCore\t.*expand SelectValue .*\.gotoIfNot .*=> \d+ \.set .*\.arg"m, report)
end

@testset "the primitive registry names constructors of the Lean PrimTag" begin
    source = read(joinpath(ROOT, "lean", "Vjl", "Model", "IR.lean"), String)
    block = match(r"^inductive PrimTag where\n((?:  \|.*\n)+)"m, source)
    @test block !== nothing
    constructors = Set(Symbol(m[1]) for m in eachmatch(r"^  \| (\w+)"m, block[1]))
    @test :vecPush in constructors && :checked in constructors
    for (tag, i) in VJL.PRIMITIVES
        @test tag in constructors
        @test i.guard === nothing || i.guard in constructors
        @test i.storage in (:none, :write, :resize)
        @test (i.storage === :none) == isempty(i.julia_name)
        @test i.header in (:none, :read, :result)
        @test i.growth in (:none, :element, :bulk)
        @test i.growth_start in (:none, :empty, :filled)
        @test i.growth_start === :none || i.fresh
    end
end

@testset "an @invariant names the loop variable in scope where several share its name" begin
    _, ctx = VJL.compile_file(joinpath(@__DIR__, "fixtures", "loop_scope_fixture.jl"))
    texts = Dict(VJL.translate_cuts!(ctx))
    text = texts["count_twice.loop1"]
    @test occursin("(i = i_state)", text)
    @test occursin("(s = (i - (1 : Int)))", text)
    @test !occursin("i_2", text)
end

@testset "witness candidates that cannot be built or copied are skipped" begin
    program, _ = VJL.compile_file(joinpath(@__DIR__, "fixtures", "witness_fixture.jl"))
    @test occursin("def range_start.witness", program)
    @test !occursin("def opaque_count.witness", program)
    @test occursin("def opaque_count.Satisfiable", program)
end
