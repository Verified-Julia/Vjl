# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function package_root(file::String)
    dir = dirname(file)
    while true
        isfile(joinpath(dir, "Project.toml")) && return dir
        parent = dirname(dir)
        parent == dir && return nothing
        dir = parent
    end
end

function package_directory(path::String)
    file = abspath(path)
    dir = package_root(file)
    dir === nothing && return nothing
    return isdir(joinpath(dir, "vjl")) && startswith(file, joinpath(dir, "src") * "/") ? dir : nothing
end

function package_proof_directory(path::String)
    file = abspath(path)
    endswith(file, ".lean") || return nothing
    dir = package_root(file)
    dir === nothing && return nothing
    return startswith(file, joinpath(dir, "vjl") * "/") ? dir : nothing
end

function package_proof_source(path::String)
    file = abspath(path)
    endswith(file, ".lean") || return nothing
    dir = package_root(file)
    dir === nothing && return nothing
    proofs = joinpath(dir, "vjl") * "/"
    startswith(file, proofs) || return nothing
    source = joinpath(dir, "src", file[length(proofs)+1:end-5] * ".jl")
    return isfile(source) ? source : nothing
end

function vjl_environment()
    return filter(p -> !(first(p) in ("JULIA_PROJECT", "JULIA_LOAD_PATH")), ENV)
end

function run_vjl(args)
    out, err = IOBuffer(), IOBuffer()
    cmd = setenv(`$(joinpath(VJL.ROOT, "bin", "vjl")) $args`, vjl_environment())
    proc = run(pipeline(ignorestatus(cmd); stdout = out, stderr = err))
    return proc.exitcode, String(take!(out)), String(take!(err))
end

function stamp(h::UInt64, file::String)
    isfile(file) || return h
    st = stat(file)
    return hash((file, st.mtime, st.size), h)
end

function toml_or_empty(file::String)
    isfile(file) || return Dict{String,Any}()
    try
        return Base.parsed_toml(file)
    catch
        return Dict{String,Any}()
    end
end

directory_key(path) = String(rstrip(normpath(path), '/'))

function local_dependencies(dir::String)
    found = String[]
    for name in ("Project.toml", "JuliaProject.toml"), (_, source) in get(toml_or_empty(joinpath(dir, name)), "sources", Dict{String,Any}())
        source isa AbstractDict && haskey(source, "path") && push!(found, directory_key(joinpath(dir, source["path"])))
    end
    for name in ("Manifest.toml", "JuliaManifest.toml")
        deps = get(toml_or_empty(joinpath(dir, name)), "deps", Dict{String,Any}())
        deps isa AbstractDict || continue
        for (_, entries) in deps, entry in entries
            entry isa AbstractDict && haskey(entry, "path") && push!(found, directory_key(joinpath(dir, entry["path"])))
        end
    end
    return unique(found)
end

function package_fingerprint(dir::String)
    h = UInt64(0)
    seen = Set{String}()
    todo = [directory_key(dir)]
    while !isempty(todo)
        d = popfirst!(todo)
        d in seen && continue
        push!(seen, d)
        for name in ("Project.toml", "JuliaProject.toml", "Manifest.toml", "JuliaManifest.toml")
            h = stamp(h, joinpath(d, name))
        end
        src = joinpath(d, "src")
        if isdir(src)
            for (base, _, files) in walkdir(src), f in sort(files)
                h = stamp(h, joinpath(base, f))
            end
        end
        append!(todo, local_dependencies(d))
    end
    return h
end

function package_worker_command(dir::String)
    environment = merge(vjl_environment(),
                        Dict("JULIA_LOAD_PATH" => join(["@", joinpath(ROOT, "lsp"), joinpath(ROOT, "compiler"), "@stdlib"], ':')))
    code = "using VJLLanguageServer; exit(VJLLanguageServer.package_worker_main(ARGS[1], ARGS[2]))"
    return setenv(`$(julia_executable()) --project=$dir --startup-file=no --history-file=no -e $code -- $dir`, environment)
end

const PACKAGE_WORKERS = Dict{String,Any}()
const PACKAGE_LOCK = ReentrantLock()

function package_client(dir::String)
    fingerprint = package_fingerprint(dir)
    Base.@lock PACKAGE_LOCK begin
        current = get(PACKAGE_WORKERS, dir, nothing)
        current !== nothing && current[1] == fingerprint && return current[2]
        current === nothing || Base.@lock current[2].lock stop_worker!(current[2])
        client = WorkerClient(package_worker_command(dir); limit = typemax(Int))
        PACKAGE_WORKERS[dir] = (fingerprint, client)
        return client
    end
end

forward_progress(p, partial) = progress(p["message"], p["percentage"]; partial)

function analyse_package(dir::String, loaded::Loaded, text::String)
    result = loaded.result
    result["package"] = dir
    if !isfile(loaded.path) || read(loaded.path, String) != text
        push!(result["diagnostics"], diagnostic("load", "VJL analyses a file of the package $(basename(dir)) as saved; save it to update"))
        return result
    end
    found = try
        call_worker(package_client(dir), "analyse", Dict{String,Any}("path" => loaded.path); timeout = 1800, progress = forward_progress)
    catch e
        e isa InterruptException && rethrow()
        push!(result["diagnostics"], diagnostic("internal", "the analysis of the package failed:\n" * sprint(showerror, e)))
        return result
    end
    loaded.program = get(found, "program", nothing)
    delete!(found, "program")
    merge!(result, found)
    return result
end

package_evaluate(dir::String, path::String, expressions) =
    call_worker(package_client(dir), "evaluate", Dict{String,Any}("path" => path, "expressions" => expressions); timeout = 1800)

function package_failure(e)
    e isa VJL.Unsupported && return diagnostic("unsupported", e.msg)
    e isa VJL.Failure && return diagnostic(e.kind == "infrastructure-error" ? "internal" : "unsupported", e.msg)
    return diagnostic("internal", sprint(showerror, e))
end

function package_summaries!(result, session, unit, program, ctx)
    modules = VJL.tree(session, unit.package.mod)
    path = unit.file
    result["functions"] = [function_summary(ctx, fn, program, path) for fn in ctx.fns if fn.user || VJL.hascontract(fn)]
    result["specs"] = [spec_summary(s, program, path) for m in modules for s in VJL.module_specs(ctx, m)]
    result["library"] = [library_summary(s) for s in ctx.library]
    docs = Dict{String,Any}()
    foreach(m -> merge!(docs, documentation(m)), modules)
    result["docs"] = docs
    sigs = Any[m.sig for m in unit.methods if concrete_signature(m.sig)]
    for fn in ctx.fns
        fn.user && !(fn.sig in sigs) && method_location(which(fn.sig))[1] == path && push!(sigs, fn.sig)
    end
    for (sig, m) in ctx.instances
        m in unit.methods && !(sig in sigs) && push!(sigs, sig)
    end
    for sig in sigs[1:min(end, 400)]
        try
            push!(result["methods"], typed_method(sig, path))
        catch
        end
    end
    result["fragments"] = fragments(program, ["Claims"])
    result["loops"] = loop_defaults(program)
    result["proof"] = Base.invokelatest(VJL.automatic_proof, unit.name, ctx)
    return result
end

const PACKAGE_SESSION = Ref{Any}(nothing)
const PACKAGE_FILES = Dict{String,Loaded}()

function package_session_once(dir::String)
    if PACKAGE_SESSION[] === nothing
        progress("loading the package", 5)
        PACKAGE_SESSION[] = try
            VJL.package_session(dir)
        catch e
            e isa InterruptException && rethrow()
            e
        end
    end
    found = PACKAGE_SESSION[]
    found isa Exception && throw(found)
    return found
end

function unit_module(session, unit)
    isempty(unit.methods) && return session.root.mod
    return parentmodule(first(unit.methods))
end

function package_analysis(dir::String, path::String)
    result = Dict{String,Any}("module" => splitext(basename(path))[1], "diagnostics" => Any[], "functions" => Any[],
                              "specs" => Any[], "library" => Any[], "methods" => Any[], "docs" => Dict{String,Any}(),
                              "fragments" => Any[], "loops" => Dict{String,Any}(), "proof" => nothing, "compiled" => false,
                              "loaded" => false)
    loaded = Loaded(path, UInt64(0), result["module"], nothing, nothing, nothing, result)
    try
        session, units = package_session_once(dir)
        result["loaded"] = true
        loaded.mod = session.root.mod
        unit = VJL.select_unit(units, session.root.dir, path)
        result["module"] = unit.name
        loaded.name = unit.name
        loaded.mod = unit_module(session, unit)
        progress("translating the contracts to Lean", 35)
        program, ctx = VJL.compile_unit(session, unit)
        loaded.ctx = ctx
        loaded.program = program
        result["compiled"] = true
        progress("summarising the functions", 85)
        Base.invokelatest(package_summaries!, result, session, unit, program, ctx)
    catch e
        e isa InterruptException && rethrow()
        push!(result["diagnostics"], package_failure(e))
    end
    return loaded
end

function package_handle(dir::String, method, params)
    path = params["path"]
    loaded = get!(() -> package_analysis(dir, path), PACKAGE_FILES, path)
    method == "analyse" && return merge(loaded.result, Dict{String,Any}("program" => loaded.program))
    method == "evaluate" && return evaluate_loaded(loaded, params["expressions"])
    error("unknown package worker method $method")
end

package_worker_main(dir::String, socket::String) = worker_main(socket; handle = (method, params) -> package_handle(dir, method, params))

function package_proof(loaded::Loaded)
    result = loaded.result
    return result["compiled"] ? result["proof"] : nothing
end

function package_generate(dir::String, path::String)
    code, out, err = run_vjl(["gen", "--package", dir, path])
    code == 0 || error(strip(err * out))
    written = String(strip(out))
    return Dict{String,Any}("path" => written, "changed" => true)
end
