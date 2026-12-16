# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const ROOT = normpath(joinpath(@__DIR__, ".."))
const VJL = joinpath(ROOT, "bin", "vjl")
include("examples.jl")

struct Case
    name::String
    source::String
    proof::Union{Nothing,String}
    expect::Union{Nothing,String}
end

function cases(dir, rejected, prefix = "")
    found = Case[]
    expected = Dict{String,String}()
    if rejected
        for line in eachline(joinpath(dir, "EXPECTED"))
            name, reason = split(line, ": "; limit = 2)
            expected[name] = strip(reason)
        end
    end
    for file in sort(readdir(dir))
        endswith(file, ".jl") || continue
        source = joinpath(dir, file)
        proof = replace(source, r"\.jl$" => ".lean")
        expect = nothing
        if rejected
            name = file[1:end-3]
            haskey(expected, name) || error("test/rejected/EXPECTED has no line for $name")
            expect = expected[name]
        end
        push!(found, Case(prefix * file[1:end-3], source,
                          isfile(proof) ? proof : nothing, expect))
    end
    return found
end

function run_case(c::Case)
    cmd = c.proof === nothing ? `$VJL verify $(c.source)` : `$VJL verify $(c.source) $(c.proof)`
    out = IOBuffer()
    started = time()
    proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = out))
    text = String(take!(out))
    ok = if c.expect === nothing
        success(proc) && occursin(r"^verified: "m, text)
    else
        proc.termsignal == 0 && proc.exitcode == 1 && occursin(r"^rejected: "m, text) && occursin(c.expect, text)
    end
    return ok, text, time() - started
end

function command_case(name, cmd)
    out = IOBuffer()
    started = time()
    proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = out))
    text = String(take!(out))
    return success(proc), text, time() - started
end

function tactic_case(file)
    ok, text, seconds = command_case(file, Cmd(`lake env lean $(joinpath(@__DIR__, "tactics", file))`; dir = ROOT))
    return ok && !occursin("error", text) && !occursin("sorry", text), text, seconds
end

julia_script(file; project = true) = project ?
    `julia --project=$(joinpath(ROOT, "compiler")) --startup-file=no $(joinpath(@__DIR__, file))` :
    `julia --startup-file=no $(joinpath(@__DIR__, file))`

function lsp_case(name, script, projects = ["lsp"])
    for project in projects
        env = joinpath(ROOT, project)
        run(pipeline(ignorestatus(`julia --project=$env --startup-file=no -e "using Pkg; Pkg.instantiate()"`); stdout = devnull, stderr = devnull))
    end
    return command_case(name, `julia --project=$(joinpath(ROOT, "lsp")) --startup-file=no $(joinpath(ROOT, "lsp", "test", script))`)
end

function prepare_tactics()
    run(Cmd(`lake build Vjl.Proof.Logic`; dir = ROOT))
    files = sort(filter(endswith(".lean"), readdir(joinpath(@__DIR__, "tactics"))))
    gens = Dict{String,String}()
    for file in files, m in eachmatch(r"^import Gen\.(\w+)"m, read(joinpath(@__DIR__, "tactics", file), String))
        for dir in [joinpath(@__DIR__, "tactics"); example_groups()]
            source = joinpath(dir, m[1] * ".jl")
            isfile(source) && !haskey(gens, m[1]) && (gens[m[1]] = source)
        end
    end
    asyncmap(collect(values(gens)); ntasks = Sys.CPU_THREADS) do source
        run(pipeline(Cmd(`$VJL gen $source`; dir = ROOT); stdout = devnull))
    end
    isempty(gens) || run(Cmd(`lake build $(["Gen." * g for g in sort(collect(keys(gens)))])`; dir = ROOT))
    return files
end

const TIMES = joinpath(ROOT, ".lake", "test-times.tsv")

function past_times()
    times = Dict{String,Float64}()
    isfile(TIMES) || return times
    for line in eachline(TIMES)
        name, seconds = split(line, '\t'; limit = 2)
        times[name] = parse(Float64, seconds)
    end
    return times
end

function record_times(times, measured)
    for (name, seconds) in measured
        times[name] = seconds
    end
    mkpath(dirname(TIMES))
    open(TIMES, "w") do io
        for (name, seconds) in sort(collect(times))
            println(io, name, '\t', seconds)
        end
    end
end

default_jobs() = max(1, min(Sys.CPU_THREADS, Int(Sys.total_memory() ÷ (4 << 30))))

const SLOW = Set(["packages", "proof-stability", "conformance", "lean-library", "check",
                  "Hecke binary orbits", "primitive-evidence", "ReedSolomon", "IsometryBacktrack", "Partitions",
                  "Gamma64", "contracts", "ScalarMatrix", "FrequencyNormalisation", "Schoof", "ZZModRingArithmetic",
                  "SchreierSims", "SpougeGamma", "MappedSquares", "lsp", "PointCountSemiautomatic",
                  "FpFieldArithmetic", "ExactQuotient", "Convolution", "UnitInverse", "RoundQuotient"])

slow(name) = startswith(name, "scale/") || name in SLOW

function main(args)
    full = "--full" in args
    args = filter(!=("--full"), args)
    all = [reduce(vcat, [cases(dir, false) for dir in example_groups()]);
           cases(joinpath(ROOT, "test", "scale"), false, "scale/");
           cases(joinpath(ROOT, "test", "rejected"), true, "rejected/")]
    allunique(c.name for c in all) || error("two test cases share a name")
    everything = isempty(args)
    matched = Set{String}()
    selects(a, names) = any(n -> occursin(a, n), names) && (push!(matched, a); true)
    wants(names...) = everything || count(a -> selects(a, names), args) > 0
    exact(names...) = everything || count(a -> a in names && (push!(matched, a); true), args) > 0

    run(Cmd(`lake build Vjl Vjl:shared Vjl.Proof.Logic vjl-check vjl-export`; dir = ROOT))
    tasks = Pair{String,Function}[]
    for c in (everything ? all : filter(c -> count(a -> selects(a, (c.name,)), args) > 0, all))
        push!(tasks, c.name => () -> run_case(c))
    end
    scripts = [("conformance", "conformance.jl", true, wants("conformance")),
               ("float64", "float64.jl", false, exact("float64")),
               ("spouge-gamma", "examples/spouge_gamma.jl", false, exact("spouge-gamma")),
               ("proof-stability", "proof_stability.jl", false, exact("proof-stability")),
               ("primitive-evidence", "primitive_evidence.jl", true, exact("primitive-evidence")),
               ("array-growth", "array_growth.jl", true, exact("array-growth")),
               ("typed-ir", "typed_ir.jl", true, exact("typed-ir")),
               ("lean-library", "lean_library.jl", true, exact("lean-library")),
               ("Nemo convolution", "examples/convolution.jl", true, wants("Convolution")),
               ("Nemo cmpabs", "examples/cmpabs.jl", true, wants("Cmpabs")),
               ("Nemo rounded quotient", "examples/round_quotient.jl", true, wants("RoundQuotient")),
               ("Nemo prime field arithmetic", "examples/fp_field_arithmetic.jl", true, wants("FpFieldArithmetic")),
               ("Nemo integer unit inverse", "examples/unit_inverse.jl", true, wants("UnitInverse")),
               ("Nemo residue ring arithmetic", "examples/zzmod_ring_arithmetic.jl", true, wants("ZZModRingArithmetic")),
               ("Nemo integer fits", "examples/integer_fits.jl", true, wants("IntegerFits")),
               ("Nemo exact quotient", "examples/exact_quotient.jl", true, wants("ExactQuotient")),
               ("Nemo scalar matrix comparison", "examples/scalar_matrix.jl", true, wants("ScalarMatrix")),
               ("Nemo ZZRingElem contracts", "examples/nemo_zzringelem.jl", true, wants("ZZRingElem")),
               ("Hecke Schoof residues", "examples/schoof.jl", true, wants("Schoof")),
               ("Hecke binary orbits", "examples/orbmod2.jl", true, wants("Orbmod2")),
               ("FrequencyNormalisation native comparisons", "examples/frequency_normalisation.jl", true,
                exact("FrequencyNormalisation", "frequency-normalisation")),
               ("ReedSolomon native comparisons", "examples/reed_solomon.jl", true, exact("ReedSolomon", "reed-solomon")),
               ("Partitions native comparisons", "examples/partitions.jl", true, exact("Partitions", "partitions")),
               ("contracts", "contracts.jl", true, wants("contracts")),
               ("runtime-cost", "runtime_cost.jl", true, wants("runtime-cost")),
               ("packages", "packages.jl", true, wants("packages")),
               ("check", "check.jl", false, exact("check"))]
    for (name, file, project, selected) in scripts
        selected && push!(tasks, name => () -> command_case(name, julia_script(file; project)))
    end
    if wants("tactics")
        for file in prepare_tactics()
            push!(tasks, "tactics/" * file => () -> tactic_case(file))
        end
    end
    wants("lsp") && push!(tasks, "lsp" => () -> lsp_case("lsp", "protocol.jl"))
    if "lsp-julia-ls" in args
        push!(matched, "lsp-julia-ls")
        push!(tasks, "lsp-julia-ls" => () -> lsp_case("lsp-julia-ls", "julia_ls.jl", ["lsp", joinpath("lsp", "julia-ls")]))
    end
    if exact("snapshot")
        push!(tasks, "snapshot" => () -> mktempdir(dir -> command_case("snapshot", `$(julia_script("snapshot.jl")) $dir`)))
    end
    unmatched = setdiff(args, matched)
    isempty(unmatched) || (println("no test matches ", join(unmatched, ", ")); return 1)
    left = everything && !full ? [first(t) for t in tasks if slow(first(t))] : String[]
    filter!(t -> !(first(t) in left), tasks)

    jobs = parse(Int, get(ENV, "VJL_JOBS", string(default_jobs())))
    previous = past_times()
    order = sort(collect(eachindex(tasks)); by = i -> -get(previous, first(tasks[i]), Inf))
    results = Vector{Any}(undef, length(tasks))
    queue = Channel{Int}(length(tasks))
    foreach(i -> put!(queue, i), order)
    close(queue)
    @sync for _ in 1:jobs
        @async for i in queue
            results[i] = try
                last(tasks[i])()
            catch e
                (false, sprint(showerror, e), 0.0)
            end
        end
    end
    record_times(previous, [first(t) => r[3] for (t, r) in zip(tasks, results)])
    failures = String[]
    for ((name, _), (ok, text, seconds)) in zip(tasks, results)
        println(ok ? "ok   " : "FAIL ", rpad(name, 27), " ", round(seconds; digits = 1), "s")
        ok || (push!(failures, name); println(join("     " .* split(strip(text), '\n')[1:min(end, 40)], "\n")))
    end
    println(isempty(failures) ? "all passed" : "failed: " * join(failures, ", "))
    isempty(left) || println("left out ", length(left), " slow tests; `julia test/run.jl --full` runs them too")
    return isempty(failures) ? 0 : 1
end

exit(main(ARGS))
