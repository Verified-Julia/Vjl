# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJL

const ROOT = normpath(joinpath(@__DIR__, ".."))
include("examples.jl")

function conformance_text(path::String)
    mod = VJL.load_program(path)
    cases = Base.invokelatest(getglobal, mod, :CASES)
    function attempt(ctx)
        io = IOBuffer()
        for (f, args) in cases
            sig = Tuple{typeof(f),map(typeof, args)...}
            try
                Base.invokelatest(VJL.function_id!, ctx, sig)
            catch e
                e isa VJL.Unsupported || rethrow()
                println(io, "unsupported: ", e.msg)
            end
        end
        VJL.name_functions!(ctx)
        Base.invokelatest(VJL.emit_program, io, ctx)
        return String(take!(io))
    end
    try
        return attempt(Base.invokelatest(VJL.Context, mod))
    catch e
        e isa VJL.NeedExceptions || rethrow()
    end
    VJL.exception_cell!(mod)
    return attempt(Base.invokelatest(VJL.Context, mod; exceptions = true))
end

function program_text(path::String)
    try
        return VJL.compile_file(path)[1]
    catch e
        e isa VJL.Failure && return e.kind * ": " * e.msg * "\n"
        e isa VJL.Unsupported || rethrow()
        return "unsupported: " * e.msg * "\n"
    end
end

const SETS = (("test/conformance", conformance_text), ("examples", program_text), ("test/tactics", program_text),
              ("test/rejected", program_text), ("test/scale", program_text))

default_jobs() = max(1, min(Sys.CPU_THREADS, Int(Sys.total_memory() ÷ (2 << 30))))

function main(args)
    if length(args) == 4 && args[1] == "--one"
        dir, file, target = args[2:4]
        text = only(t for (d, t) in SETS if dir == d || startswith(dir, d * "/"))
        write(target, replace(text(joinpath(ROOT, dir, file)), ROOT => ""))
        return 0
    end
    length(args) == 1 || error("usage: julia --project=compiler test/snapshot.jl DIRECTORY")
    out = abspath(mkpath(args[1]))
    dirs = [d == "examples" ? relpath.(example_groups(), ROOT) : [d] for (d, _) in SETS]
    jobs = [(dir, file) for dir in reduce(vcat, dirs) for file in sort(readdir(joinpath(ROOT, dir))) if endswith(file, ".jl")]
    failures = String[]
    asyncmap(jobs; ntasks = parse(Int, get(ENV, "VJL_JOBS", string(default_jobs())))) do (dir, file)
        target = joinpath(out, replace(dir, "/" => "_") * "_" * file * ".lean")
        cmd = `$(Base.julia_cmd()) --project=$(joinpath(ROOT, "compiler")) --startup-file=no $(@__FILE__) --one $dir $file $target`
        log = IOBuffer()
        success(pipeline(ignorestatus(cmd); stdout = log, stderr = log)) && return
        push!(failures, joinpath(dir, file))
        println(stderr, joinpath(dir, file), ":\n", String(take!(log)))
    end
    isempty(failures) || (println("snapshot failed for ", join(sort(failures), ", ")); return 1)
    println("wrote $(length(jobs)) files to $out; compare two runs with diff -r")
    return 0
end

exit(main(ARGS))
