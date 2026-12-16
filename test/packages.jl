# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test

const ROOT = normpath(joinpath(@__DIR__, ".."))
const VJL = joinpath(ROOT, "bin", "vjl")
const WORK = mktempdir()
const DEPOT = joinpath(WORK, "depot")
const ENVIRONMENT = merge(filter(p -> !(first(p) in ("JULIA_PROJECT", "JULIA_LOAD_PATH")), ENV),
                          Dict("JULIA_DEPOT_PATH" => join([DEPOT; DEPOT_PATH], ":"), "VJL_CACHE" => joinpath(WORK, "cache")))

function capture(cmd)
    out = IOBuffer()
    proc = run(pipeline(ignorestatus(setenv(cmd, ENVIRONMENT)); stdout = out, stderr = out))
    return proc.exitcode, String(take!(out))
end

julia_in(dir, code) = capture(`$(Base.julia_cmd()) --startup-file=no --project=$dir -e $code`)

verify(dir, options...) = capture(`$VJL verify --package $dir $options`)

function edit(path, old, new)
    text = read(path, String)
    occursin(old, text) || error("$old is not in $path")
    write(path, replace(text, old => new; count = 1))
end

function copy_packages(dest)
    mkpath(dest)
    for name in ("Combinat", "Tournament")
        target = joinpath(dest, name)
        cp(joinpath(ROOT, "examples", "packages", name), target)
        rm(joinpath(target, "Manifest.toml"); force = true)
        rm(joinpath(target, "vjl", "receipt.tsv"); force = true)
        edit(joinpath(target, "Project.toml"), "path = \"../../../contracts\"", "path = \"$(joinpath(ROOT, "contracts"))\"")
    end
    for name in ("Combinat", "Tournament")
        code, text = julia_in(joinpath(dest, name), "using Pkg; Pkg.instantiate()")
        code == 0 || error("cannot instantiate $name:\n$text")
    end
    return joinpath(dest, "Combinat"), joinpath(dest, "Tournament")
end

lines(text) = split(text, '\n')

function report_section(text, header)
    out = String[]
    inside = false
    for l in lines(text)
        if startswith(l, header)
            inside = true
        elseif inside && startswith(l, "  ")
            push!(out, l)
        else
            inside = false
        end
    end
    return join(out, "\n")
end

const COMBINAT, TOURNAMENT = copy_packages(joinpath(WORK, "good"))

@testset "a precompiled package compiles like the same source as a script" begin
    fixture = joinpath(WORK, "VjlFixture")
    cp(joinpath(@__DIR__, "packages", "VjlFixture"), fixture)
    rm(joinpath(fixture, "Manifest.toml"); force = true)
    edit(joinpath(fixture, "Project.toml"), "path = \"../../../contracts\"", "path = \"$(joinpath(ROOT, "contracts"))\"")
    code, text = julia_in(fixture, "using Pkg; Pkg.instantiate(); Pkg.precompile(); using VjlFixture; println(Base.isprecompiled(Base.PkgId(VjlFixture)))")
    @test code == 0 && occursin("true", text) || println(text)
    code, packaged = capture(`$VJL emit --package $fixture src/program.jl`)
    @test code == 0 || println(packaged)
    code, script = capture(`$VJL emit $(joinpath(fixture, "src", "program.jl"))`)
    @test code == 0 || println(script)
    @test replace(packaged, "VjlFixture.program" => "program") == script
    @test occursin("lib_scale__i64.Realizable", script) && occursin("double__i32.Claim", script)
    code, text = verify(fixture)
    @test code == 0 || println(text)
    @test occursin("verified: VjlFixture.sumto(::Int64)", text)
    @test occursin("verified: VjlFixture.Inner.sumto(::Int64)", text)
    @test occursin("verified: VjlFixture.double(::Int32)", text)
    @test occursin("assuming 2 library contracts:", text)
    @test occursin(r"VjlFixture.scale\(::Int64\) +src/program.jl:23", text)
end

@testset "precompiled packages" begin
    code, text = julia_in(TOURNAMENT, "using Pkg; Pkg.precompile()")
    @test code == 0 || println(text)
    @test isdir(joinpath(DEPOT, "compiled", "v$(VERSION.major).$(VERSION.minor)", "Combinat"))
    @test isdir(joinpath(DEPOT, "compiled", "v$(VERSION.major).$(VERSION.minor)", "Tournament"))
    code, text = julia_in(TOURNAMENT, """
        t = time()
        using VJLContracts
        println("contracts loaded in ", time() - t)
        using Combinat, Tournament
        ids = [Base.PkgId(Combinat), Base.PkgId(Tournament), Base.PkgId(VJLContracts)]
        println("precompiled ", all(Base.isprecompiled, ids))
        r = Combinat.__vjl__
        println("annotations ", length(r.annotations), " declarations ", length(r.declarations))
        println("submodule ", length(Combinat.Perms.__vjl__.annotations))
        println("docs ", occursin("halfway", string(@doc Combinat.midpoint)), " ",
                occursin("smaller than", string(@doc Combinat.below)), " ",
                occursin("Permutations", string(@doc Combinat.Perms)))
        println("runs ", Combinat.triangular(10), " ", Tournament.games(4))
        """)
    @test code == 0 || println(text)
    @test occursin("precompiled true", text)
    m = match(r"contracts loaded in ([0-9.e-]+)", text)
    @test m !== nothing && parse(Float64, m[1]) < 0.1
    m = match(r"annotations (\d+) declarations (\d+)", text)
    @test m !== nothing && parse(Int, m[1]) > 0 && parse(Int, m[2]) >= 3
    @test occursin("submodule 2", text)
    @test occursin("docs true true true", text)
    @test occursin("runs 55 6", text)
end

@testset "verify packages" begin
    code, text = verify(COMBINAT)
    @test code == 0 || println(text)
    for f in ("Combinat.triangular(::Int64)", "Combinat.midpoint(::Int32, ::Int32)", "Combinat.midpoint(::Int64, ::Int64)",
              "Combinat.count_below(::Vector{Int64}, ::Int64)", "Combinat.Perms.first_index(::Vector{Int64}, ::Int64)")
        @test occursin("verified: $f", text)
    end
    @test occursin("(vjl/search.lean)", text)
    @test occursin("Combinat: 3 of 3 files with contracts verified", text)
    code, text = verify(TOURNAMENT)
    @test code == 0 || println(text)
    proved = report_section(text, "relying on")
    @test occursin("Combinat.triangular(::Int64)", proved)
    @test occursin("Combinat.first_index(::Vector{Int64}, ::Int64)", proved)
    @test !occursin("assuming", text)
    for (caller, callee) in (("Tournament.standings", "Combinat.search"), ("Tournament.standings", "Tournament.rounds"),
                             ("Tournament.rounds", "Combinat.counting"))
        @test occursin("checking that the contracts $caller assumes follow from those $callee proves", text)
    end
    @test isfile(joinpath(TOURNAMENT, "vjl", "receipt.tsv"))
    code, text = verify(TOURNAMENT)
    @test code == 0
    @test occursin("2 unchanged since a cached verdict", text)
    code, text = verify(TOURNAMENT, "--no-cache", "--file", "src/rounds.jl")
    @test code == 0
    @test occursin("verified: Tournament.games(::Int64)", text) && !occursin("cached", text)
    @test !occursin("rank_of", text)
    code, text = julia_in(TOURNAMENT, "using VJLContracts, Tournament; foreach(println, VJLContracts.check_environment(Tournament)); println(\"checked\")")
    @test code == 0 && strip(text) == "checked" || println(text)
end

@testset "rejected: a false contract" begin
    combinat, _ = copy_packages(joinpath(WORK, "false"))
    edit(joinpath(combinat, "src", "counting.jl"), "@ensures result == n * (n + 1) ÷ 2", "@ensures result == n * (n + 1) ÷ 2 + 1")
    code, text = verify(combinat)
    @test code == 1
    @test occursin("rejected: src/counting.jl", text)
    @test !occursin("verified: Combinat.triangular", text)
end

@testset "rejected: a stale cache entry" begin
    _, tournament = copy_packages(joinpath(WORK, "stale"))
    code, text = verify(tournament)
    @test code == 0 || println(text)
    edit(joinpath(tournament, "src", "rounds.jl"), "return triangular(teams - 1)", "return triangular(teams)")
    code, text = verify(tournament)
    @test code == 1
    @test occursin("rejected: src/rounds.jl", text)
    @test !occursin("verified: Tournament.games", text)
    edit(joinpath(tournament, "src", "rounds.jl"), "return triangular(teams)", "return triangular(teams - 1)")
    edit(joinpath(tournament, "vjl", "standings.lean"), "hk.1 hk.2", "hk.2 hk.1")
    code, text = verify(tournament)
    @test code == 1
    @test occursin("rejected: src/standings.jl", text)
    @test !occursin("verified: Tournament.total_games", text)
end

@testset "rejected: a dependency whose proof is broken" begin
    combinat, tournament = copy_packages(joinpath(WORK, "broken"))
    edit(joinpath(combinat, "vjl", "search.lean"), "rw [show (v.length : Int) = 0 by lia, below_zero]", "sorry")
    code, text = verify(tournament)
    proved = report_section(text, "relying on")
    assumed = report_section(text, "assuming")
    @test !occursin("Combinat.first_index", proved)
    @test occursin("Combinat.first_index(::Vector{Int64}, ::Int64)", assumed)
    @test occursin("the proof of src/search.jl does not check", assumed)
    @test occursin("Combinat.triangular(::Int64)", proved)
    code, text = verify(combinat)
    @test code == 1 && occursin("rejected: src/search.jl", text)
end

@testset "rejected: a redefinition after verification" begin
    code, text = julia_in(TOURNAMENT, """
        using VJLContracts, Tournament, Combinat
        @eval Combinat triangular(n::Int64) = 0
        foreach(println, VJLContracts.check_environment(Tournament))
        """)
    @test code == 0
    @test occursin("relies on Tuple{typeof(Combinat.triangular), Int64} (contract)", text)
    @test occursin("this process calls the method at", text)
    edit(joinpath(COMBINAT, "src", "search.jl"), "How many elements", "The number of elements")
    code, text = julia_in(TOURNAMENT, "using VJLContracts, Tournament; foreach(println, VJLContracts.check_environment(Tournament))")
    @test occursin("Combinat/src/search.jl:9, and that file has changed since it was verified", text)
end

@testset "instances from the precompile workload and a script" begin
    combinat, _ = copy_packages(joinpath(WORK, "instances"))
    edit(joinpath(combinat, "src", "Combinat.jl"), "include(\"Perms/Perms.jl\")",
         "include(\"Perms/Perms.jl\")\n\nprecompile(midpoint, (Int16, Int16))")
    script = joinpath(WORK, "workload.jl")
    write(script, "using Combinat\nCombinat.midpoint(Int8(1), Int8(5))\n")
    code, text = capture(`$VJL instances --package $combinat --run $script`)
    @test code == 0 || println(text)
    @test occursin("# src/counting.jl", text)
    @test occursin("@instance midpoint(::Int16, ::Int16)", text)
    @test occursin("@instance midpoint(::Int8, ::Int8)", text)
    @test !occursin("@instance midpoint(::Int64, ::Int64)", text)
end

@testset "init" begin
    dir = joinpath(WORK, "Fresh")
    mkpath(joinpath(dir, "src"))
    write(joinpath(dir, "Project.toml"), "name = \"Fresh\"\nuuid = \"5b0e7f3a-1c2d-4e5f-8a9b-0c1d2e3f4a5b\"\nversion = \"0.1.0\"\n")
    write(joinpath(dir, "src", "Fresh.jl"), """
        module Fresh
        using VJLContracts
        function next(x::Int64)
            @requires x < typemax(Int64)
            @ensures result == x + 1
            return x + 1
        end
        end
        """)
    code, text = capture(`$VJL init $dir`)
    @test code == 0 || println(text)
    @test isdir(joinpath(dir, "vjl"))
    @test isfile(joinpath(dir, ".github", "workflows", "vjl.yml"))
    @test occursin("VJLContracts.verify_package(Fresh)", read(joinpath(dir, "test", "runtests.jl"), String))
    project = read(joinpath(dir, "Project.toml"), String)
    @test occursin("VJLContracts = \"b522032a-a50e-49fe-90c9-ff972acb8213\"", project) && occursin("[targets]", project)
    code, again = capture(`$VJL init $dir`)
    @test code == 0 && occursin("already set up", again)
    code, text = julia_in(dir, "using Pkg; Pkg.instantiate()")
    @test code == 0 || println(text)
    code, text = verify(dir)
    @test code == 0 || println(text)
    @test occursin("verified: Fresh.next(::Int64)", text)
end

@testset "pilot: a package relying on NemoContracts" begin
    if Base.identify_package("Nemo") === nothing
        @test_skip "Nemo is not installed"
    else
        dest = joinpath(WORK, "pilot")
        mkpath(dest)
        nemo, units = joinpath(dest, "NemoContracts"), joinpath(dest, "ZZUnits")
        for (name, target) in (("NemoContracts", nemo), ("ZZUnits", units))
            cp(joinpath(ROOT, "examples", "packages", name), target; follow_symlinks = false)
            rm(joinpath(target, "Manifest.toml"); force = true)
            edit(joinpath(target, "Project.toml"), "path = \"../../../contracts\"", "path = \"$(joinpath(ROOT, "contracts"))\"")
        end
        rm(joinpath(nemo, "vjl"))
        symlink(joinpath(ROOT, "proofs", "Nemo"), joinpath(nemo, "vjl"))
        edit(joinpath(nemo, "src", "NemoContracts.jl"), "joinpath(@__DIR__, \"..\", \"..\", \"..\", \"contracts\", \"Nemo\", file)",
             "joinpath($(repr(joinpath(ROOT, "examples", "contracts", "Nemo"))), file)")
        code, text = julia_in(units, "using Pkg; Pkg.instantiate()")
        @test code == 0 || println(text)
        code, text = verify(units)
        @test code == 0 || println(text)
        @test occursin("verified: ZZUnits.unit_inverse(::Nemo.ZZRingElem)", text)
        assumed = report_section(text, "assuming 4 library contracts")
        @test occursin(r"cmp\(::Nemo.ZZRingElem, ::Int64\) +\S*examples/contracts/Nemo/ZZRingElemComparison.jl:8", assumed)
        @test !occursin("relying on", text)
    end
end
