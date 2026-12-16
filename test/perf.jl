# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const ROOT = normpath(joinpath(@__DIR__, ".."))
const VJL = joinpath(ROOT, "bin", "vjl")
const BASELINE = joinpath(@__DIR__, "perf.tsv")
const GEN = joinpath(ROOT, ".lake", "gen", "Gen")
const DYNLIB = joinpath(ROOT, ".lake", "build", "lib", "libvjl_Vjl." * Base.Libc.Libdl.dlext)
const SCALE = joinpath(@__DIR__, "scale")
include("examples.jl")

function timed(proof)
    report = tempname()
    dl = isfile(DYNLIB) ? ["--load-dynlib=" * DYNLIB] : String[]
    cmd = Cmd(`/usr/bin/time -f "%e %M" -o $report lake env lean $dl $proof`; dir = ROOT)
    proc = run(pipeline(ignorestatus(cmd); stdout = devnull, stderr = devnull))
    seconds, kb = parse.(Float64, split(last(split(strip(read(report, String)), "\n"))))
    return proc.exitcode == 0, seconds, kb / 1024
end

function checked(source, proof)
    report = tempname()
    cache = mktempdir()
    cmd = addenv(`/usr/bin/time -f "%e %M" -o $report $VJL check $source $proof`, "VJL_TIMING" => "1", "VJL_CACHE" => cache)
    output = IOBuffer()
    proc = run(pipeline(ignorestatus(cmd); stdout = output, stderr = output))
    rm(cache; recursive = true)
    phase = match(r"^vjl timing\s+(\S+) s  proof modules$"m, String(take!(output)))
    kb = parse(Float64, last(split(strip(read(report, String)))))
    return proc.exitcode == 0 && phase !== nothing, phase === nothing ? 0.0 : parse(Float64, phase[1]), kb / 1024
end

local_modules(dir, name) = isdir(joinpath(dir, name)) && any(endswith(".lean"), readdir(joinpath(dir, name)))

function measure(key)
    name = basename(key)
    dir = startswith(key, "scale/") ? SCALE : dirname(example_source(name))
    source = joinpath(dir, name * ".jl")
    given = joinpath(dir, name * ".lean")
    write(joinpath(GEN, name * ".lean"), read(`$VJL emit $source`, String))
    run(pipeline(Cmd(`lake build Gen.$name`; dir = ROOT); stdout = devnull))
    isfile(given) && local_modules(dir, name) && return (checked(source, given)..., "given, with its modules")
    isfile(given) && return (timed(given)..., "given")
    path = tempname() * ".lean"
    write(path, read(`$VJL proof $source`, String))
    return (timed(path)..., "automatic")
end

function verdict_times(names)
    clients = ["Gamma64", "ScaleReading", "SchreierSims", "Convolution"]
    isempty(names) || all(in(clients), names) || error("choose a verdict benchmark from " * join(clients, ", "))
    println("program\tJulia (s)\tlibrary (s)\tstatement (s)\tproof modules (s)\texport (s)\tkernel (s)\twall (s)")
    selected = isempty(names) ? clients : names
    for name in selected
        dir = name == "ScaleReading" ? joinpath(@__DIR__, "proof_stability") : dirname(example_source(name))
        cmd = addenv(`$VJL verify $(joinpath(dir, "$name.jl")) $(joinpath(dir, "$name.lean"))`, "VJL_TIMING" => "1")
        output = IOBuffer()
        start = time_ns()
        proc = run(pipeline(ignorestatus(cmd); stdout = output, stderr = output))
        wall = (time_ns() - start) / 1e9
        log = String(take!(output))
        success(proc) && occursin(r"^verified: "m, log) || error(log)
        phases = Dict(m[2] => parse(Float64, m[1]) for m in eachmatch(r"^vjl timing\s+(\S+) s  (.+)$"m, log))
        times = [phases["Julia lowering and contract translation"], phases["source-checked VJL library"],
                 phases["trusted Gen.$name"], phases["proof modules"], phases["proof export"], phases["kernel replay"], wall]
        println(name, '\t', join(round.(times; digits = 3), '\t'))
        flush(stdout)
    end
    return 0
end

function read_baseline()
    baseline = Dict{String,Tuple{Float64,Float64}}()
    isfile(BASELINE) && for line in eachline(BASELINE)
        n, s, m = split(line, '\t')
        baseline[n] = (parse(Float64, s), parse(Float64, m))
    end
    return baseline
end

function main(args)
    "--verdict" in args && return verdict_times(filter(!=("--verdict"), args))
    update = "--update" in args
    programs(dir, prefix) = [prefix * f[1:end-3] for f in readdir(dir) if endswith(f, ".jl")]
    names = sort([reduce(vcat, [programs(d, "") for d in example_groups()]); programs(SCALE, "scale/")])
    selected = filter(a -> !startswith(a, "--"), args)
    isempty(selected) || filter!(n -> any(a -> occursin(a, n), selected), names)
    baseline = read_baseline()
    mkpath(GEN)
    run(Cmd(`lake build Vjl Vjl:shared Vjl.Proof.Logic.Verify`; dir = ROOT))
    failures = String[]
    rows = Dict(n => "$n\t$s\t$(round(Int, m))" for (n, (s, m)) in baseline)
    for n in names
        ok, s, mb, kind = measure(n)
        old = get(baseline, n, nothing)
        slow = old !== nothing && s > 1.25 * old[1] + 1.0
        verdict = !ok ? "FAIL" : slow ? "SLOW" : "ok  "
        println(verdict, " ", rpad(n, 18), lpad(round(s; digits = 2), 8), " s", lpad(round(Int, mb), 7), " MB",
                old === nothing ? "" : "   (baseline $(old[1]) s)", "   ", kind)
        (ok && !slow) || push!(failures, n)
        rows[n] = "$n\t$(round(s; digits = 2))\t$(round(Int, mb))"
    end
    update && write(BASELINE, join((rows[k] for k in sort!(collect(keys(rows)))), "\n") * "\n")
    println(isempty(failures) ? "perf: all within budget" : "perf: " * join(failures, ", "))
    return isempty(failures) || update ? 0 : 1
end

exit(main(ARGS))
