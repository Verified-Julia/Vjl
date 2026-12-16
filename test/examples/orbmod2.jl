# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using SHA, Test, Nemo, VJL

const PACKAGE = joinpath(@__DIR__, "..", "..", "examples", "packages", "Orbmod2")

module OriginalOrbmod2
using Nemo
include(joinpath(Main.PACKAGE, "upstream", "OrbitsMod2.jl"))
end

module CheckedOrbmod2
using Nemo, VJL
using VJL.Spec
include(joinpath(@__DIR__, "..", "..", "examples", "contracts", "Nemo", "ZZMatrix.jl"))
for file in ("specs.jl", "Algorithm.jl", "BitsetContract.jl")
    include(joinpath(Main.PACKAGE, "src", file))
end
end

function strip_contracts(ex)
    ex isa LineNumberNode && return nothing
    ex isa Expr || return ex
    annotations = (Symbol("@requires"), Symbol("@ensures"), Symbol("@modifies"),
                   Symbol("@invariant"), Symbol("@decreases"))
    annotation(a) = a isa Expr && a.head == :macrocall && first(a.args) in annotations
    return Expr(ex.head, (strip_contracts(a) for a in ex.args if !annotation(a))...)
end

@testset "Hecke source and local singularity check" begin
    original = read(joinpath(PACKAGE, "upstream", "OrbitsMod2.jl"), String)
    @test bytes2hex(sha256(original)) == "d4ddf9b8bb1ccf2df3b4a1ed25cadfd2d66c7fabe1155d57ed86c5bb9aade025"
    original_mark = "        if _is_new_mod2!(y, seen, chunk_shift, chunk_mask)"
    checked_mark = "        iszero(y) && throw(ArgumentError(\"generator is singular modulo 2\"))\n" * original_mark
    original_words = "  seen = zeros(T, 1 << max(n - chunk_shift, 0))"
    checked_words = "  chunks = UInt128(1) << max(n - chunk_shift, 0)\n" *
        "  chunks <= typemax(Int) ÷ sizeof(T) || throw(ArgumentError(\"visited bitset exceeds addressable size\"))\n" *
        "  seen = zeros(T, Int(chunks))"
    original_domain = "  All matrices must have the same size, and `n <= 8*sizeof(T)-1`."
    checked_domain = original_domain * "\n  Each generator must be invertible modulo two. A singular generator raises `ArgumentError`.\n" *
        "  The visited bitset must fit in Julia's array address space."
    expected = replace(original, original_mark => checked_mark, original_words => checked_words,
                       original_domain => checked_domain,
                       "v = (i - 1) << chunk_shift" => "v = T(i - 1) << chunk_shift")
    submitted = read(joinpath(PACKAGE, "src", "Algorithm.jl"), String)
    @test strip_contracts(Base.remove_linenums!(Meta.parseall(submitted))) ==
          strip_contracts(Base.remove_linenums!(Meta.parseall(expected)))
    zero_map = matrix(ZZ, 1, 1, [0])
    @test OriginalOrbmod2.orbmod2(UInt64, [zero_map]) == [(1, 0), (1, 1)]
    @test_throws ArgumentError("generator is singular modulo 2") CheckedOrbmod2.orbmod2(UInt64, [zero_map])
end

@testset "UInt128 bitset addressability" begin
    @test_throws BoundsError OriginalOrbmod2.orbmod2(UInt128, [identity_matrix(ZZ, 71)])
    for n in (66, 70, 71, 127)
        @test_throws ArgumentError("visited bitset exceeds addressable size") CheckedOrbmod2.orbmod2(UInt128, [identity_matrix(ZZ, n)])
    end
    high_chunk = (Int(1) << 56) + 1
    @test (high_chunk - 1) << 7 == typemin(Int64)
    @test UInt128(high_chunk - 1) << 7 == UInt128(1) << 63
end

@testset "Orbit contract distinguishes the partition" begin
    @test !CheckedOrbmod2.orbit_input(Vector{BigInt}[])
    @test !CheckedOrbmod2.orbit_input([BigInt[2]])
    @test !CheckedOrbmod2.orbit_input([BigInt[1, 2, 1, 0]])
    @test !CheckedOrbmod2.orbit_input([BigInt[1, 1, 0]])
    @test CheckedOrbmod2.orbit_input([BigInt[0, 0]])
    generators = [BigInt[2, 2, 0, -3, 5, 6]]
    @test CheckedOrbmod2.orbit_input(generators)
    pairs = Tuple{UInt64,UInt64}[(1, 0), (2, 1), (1, 3)]
    @test CheckedOrbmod2.orbit_partition(generators, pairs)
    @test !CheckedOrbmod2.orbit_partition(generators, [(UInt64(1), UInt64(0)), pairs[3]])
    @test !CheckedOrbmod2.orbit_partition(generators, [pairs[1], (UInt64(1), UInt64(1)), pairs[3]])
    @test !CheckedOrbmod2.orbit_partition(generators, [pairs[1], (UInt64(2), UInt64(2)), pairs[3]])
    @test !CheckedOrbmod2.orbit_partition(generators, reverse(pairs))
    @test !CheckedOrbmod2.orbit_partition(generators, [pairs; pairs[end:end]])
end

const ROOT = normpath(joinpath(@__DIR__, "..", ".."))

function package_copy(dest)
    contracts = "path = \"$(joinpath(ROOT, "contracts"))\""
    for name in ("NemoContracts", "Orbmod2")
        target = joinpath(dest, name)
        cp(joinpath(ROOT, "examples", "packages", name), target; follow_symlinks = false)
        rm(joinpath(target, "Manifest.toml"); force = true)
        rm(joinpath(target, "vjl", "receipt.tsv"); force = true)
        project = joinpath(target, "Project.toml")
        write(project, replace(read(project, String), "path = \"../../../contracts\"" => contracts))
    end
    nemo = joinpath(dest, "NemoContracts")
    rm(joinpath(nemo, "vjl"))
    symlink(joinpath(ROOT, "proofs", "Nemo"), joinpath(nemo, "vjl"))
    source = joinpath(nemo, "src", "NemoContracts.jl")
    write(source, replace(read(source, String), "joinpath(@__DIR__, \"..\", \"..\", \"..\", \"contracts\", \"Nemo\", file)" =>
                                                   "joinpath($(repr(joinpath(ROOT, "examples", "contracts", "Nemo"))), file)"))
    return joinpath(dest, "Orbmod2")
end

function package_verdict(dir, cache)
    environment = merge(filter(p -> !(first(p) in ("JULIA_PROJECT", "JULIA_LOAD_PATH")), ENV), Dict("VJL_CACHE" => cache))
    log = IOBuffer()
    setup = run(pipeline(ignorestatus(setenv(`$(Base.julia_cmd()) --startup-file=no --project=$dir -e "using Pkg; Pkg.instantiate()"`,
                                             environment)); stdout = log, stderr = log))
    setup.exitcode == 0 || error("cannot instantiate $dir:\n" * String(take!(log)))
    proc = run(pipeline(ignorestatus(setenv(`$(joinpath(ROOT, "bin", "vjl")) verify --package $dir`, environment));
                        stdout = log, stderr = log))
    return proc, String(take!(log))
end

@testset "The package verifies, assuming Nemo's contracts" begin
    mktempdir() do directory
        proc, verdict = package_verdict(package_copy(directory), joinpath(directory, "cache"))
        @test proc.exitcode == 0 || println(verdict)
        @test occursin(r"^verified: Orbmod2.orbmod2\(::Type\{UInt64\}, ::Vector\{Nemo.ZZMatrix\}\) +src/Algorithm.jl:\d+ \(vjl/Algorithm.lean\)"m, verdict)
        @test occursin("Orbmod2: 1 of 1 file with contracts verified", verdict)
        assumed = match(r"^assuming (\d+) library contracts:\n((?:  .*\n?)*)"m, verdict)
        @test assumed !== nothing && assumed[1] == "4"
        if assumed !== nothing
            for callee in ("number_of_rows(::Nemo.ZZMatrix)", "number_of_columns(::Nemo.ZZMatrix)",
                           "getindex(::Nemo.ZZMatrix, ::Int64, ::Int64)", "isodd(::Nemo.ZZRingElem)")
                @test occursin(callee, assumed[2])
            end
        end
    end
end

@testset "Public verdict rejects singleton counts for a shear" begin
    algorithm = read(joinpath(PACKAGE, "src", "Algorithm.jl"), String)
    record = "push!(res, (orb_len, next))"
    @test length(findall(record, algorithm)) == 1
    mktempdir() do directory
        package = package_copy(directory)
        method = joinpath(package, "src", "Algorithm.jl")
        write(method, replace(algorithm, record => "push!(res, (one(T), next))"))

        mutant = Module()
        Core.eval(mutant, :(using Nemo, VJL))
        Base.include(mutant, method)
        shear = [matrix(ZZ, 2, 2, [1, 1, 0, 1])]
        encoding = [BigInt[2, 2, 1, 1, 0, 1]]
        observed = Base.invokelatest(() -> mutant.orbmod2(UInt64, shear))
        expected = CheckedOrbmod2.orbmod2(UInt64, shear)
        @test CheckedOrbmod2.orbit_input(encoding)
        @test expected == [(1, 0), (2, 1), (1, 2)]
        @test observed == [(1, 0), (1, 1), (1, 2)]
        @test CheckedOrbmod2.orbit_partition(encoding, expected)
        @test !CheckedOrbmod2.orbit_partition(encoding, observed)

        proc, verdict = package_verdict(package, joinpath(directory, "cache"))
        @test proc.termsignal == 0 && proc.exitcode == 1
        @test occursin(r"^rejected: src/Algorithm.jl \(vjl/Algorithm.lean\): the proof does not compile"m, verdict)
        @test occursin("Traversal.Settled", verdict) &&
              occursin("[(orb_len, next, ())]", verdict) && occursin("[(1, next, ())]", verdict)
    end
end

@testset "Addressable packed columns, worklist and orbit table" begin
    function last_capacity(T)
        limit = (typemax(Int)-2) ÷ sizeof(T)
        capacity = 0
        while true
            larger = max(capacity+1, Base.overallocation(capacity))
            larger > limit && return capacity, larger
            capacity = larger
        end
    end
    @test (typemax(Int)-2) ÷ sizeof(UInt64) == big(2)^60-1
    @test last_capacity(UInt64) == (CheckedOrbmod2.ORBIT_STACK_CAPACITY, 1204183511646884767)
    @test last_capacity(Tuple{UInt64,UInt64}) == (CheckedOrbmod2.ORBIT_PAIR_CAPACITY, 620130177755405578)
    swap = BigInt[2, 2, 0, 1, 1, 0]
    @test CheckedOrbmod2.result_storage_fits([swap], big(4), big(3))
    @test !CheckedOrbmod2.result_storage_fits([swap], big(4), big(2))
    @test CheckedOrbmod2.todo_storage_fits([swap], big(4), big(1))
    @test !CheckedOrbmod2.todo_storage_fits([swap], big(4), big(0))
    @test CheckedOrbmod2.todo_storage_fits([swap, swap], big(4), big(2))
    @test !CheckedOrbmod2.todo_storage_fits([swap, swap], big(4), big(1))
end

function orbit_reference(gens, ::Type{T}) where {T}
    n = nrows(first(gens))
    vertices = 0:(1 << n)-1
    connected = [x == y for x in vertices, y in vertices]
    for g in gens, x in vertices
        image = 0
        for j in 1:n
            parity = is_odd(sum((bit * g[i,j] for (i, bit) in
                enumerate(digits(x; base=2, pad=n))); init=ZZ(0)))
            image += Int(parity) << (j-1)
        end
        connected[x+1, image+1] = true
    end
    for k in axes(connected, 1), i in axes(connected, 1), j in axes(connected, 1)
        connected[i,j] |= connected[i,k] && connected[k,j]
    end
    return [(T(count(connected[x+1,:])), T(x)) for x in vertices if !any(connected[x+1,1:x])]
end

binary_matrix(n, code) = matrix(ZZ, n, n, [(code >> i) & 1 for i in 0:n*n-1])

function check_orbits(gens, T)
    if all(g -> is_odd(det(g)), gens)
        expected = orbit_reference(gens, T)
        @test OriginalOrbmod2.orbmod2(T, gens) == expected
        @test CheckedOrbmod2.orbmod2(T, gens) == expected
    else
        @test_throws ArgumentError("generator is singular modulo 2") CheckedOrbmod2.orbmod2(T, gens)
    end
end

@testset "Orbits of integer matrices modulo two" begin
    for n in 0:3, code in 0:(1 << (n*n))-1
        check_orbits([binary_matrix(n, code)], UInt64)
    end
    for a in 0:15, b in 0:15
        check_orbits([binary_matrix(2, a), binary_matrix(2, b)], UInt64)
    end
    for T in (UInt8, UInt16, UInt32, UInt64, UInt128)
        check_orbits([matrix(ZZ, 2, 2, [0, -3, 5, 6])], T)
        check_orbits([identity_matrix(ZZ, 7)], T)
    end
end
