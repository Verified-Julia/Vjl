# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct WorkerClient
    command::Cmd
    process::Union{Nothing,Base.Process}
    conn::Union{Nothing,IO}
    lock::ReentrantLock
    pending::Dict{Int,Channel{Any}}
    handlers::Dict{Int,Any}
    next::Int
    served::Int
    limit::Int
end

WorkerClient(command::Cmd; limit = 50) =
    WorkerClient(command, nothing, nothing, ReentrantLock(), Dict{Int,Channel{Any}}(), Dict{Int,Any}(), 0, 0, limit)

julia_executable() = joinpath(Sys.BINDIR, Base.julia_exename())

function default_worker_command()
    project = joinpath(ROOT, "lsp")
    return `$(julia_executable()) --project=$project --startup-file=no --history-file=no -e 'using VJLLanguageServer; exit(VJLLanguageServer.worker_main(ARGS[1]))'`
end

function stop_worker!(w::WorkerClient)
    p, conn = w.process, w.conn
    w.process, w.conn = nothing, nothing
    w.served = 0
    conn === nothing || try
        close(conn)
    catch
    end
    if p !== nothing && process_running(p)
        kill(p)
    end
    for (id, ch) in collect(w.pending)
        isready(ch) || put!(ch, Dict{String,Any}("id" => id, "error" => Dict("message" => "the analysis worker stopped")))
    end
    empty!(w.pending)
    empty!(w.handlers)
end

function start_worker!(w::WorkerClient)
    dir = mktempdir()
    socket = joinpath(dir, "worker.socket")
    listener = Sockets.listen(socket)
    command = Cmd(`$(w.command) $socket`; env = w.command.env, dir = w.command.dir)
    process = run(pipeline(command; stdout = stderr, stderr = stderr); wait = false)
    accepted = Channel{Any}(2)
    @async try
        put!(accepted, Sockets.accept(listener))
    catch e
        isready(accepted) || put!(accepted, e)
    end
    @async begin
        while process_running(process) && !isready(accepted)
            sleep(0.2)
        end
        isready(accepted) || put!(accepted, ErrorException("the analysis worker exited before connecting"))
    end
    conn = take!(accepted)
    close(listener)
    rm(dir; recursive = true, force = true)
    conn isa Exception && throw(conn)
    w.process, w.conn = process, conn
    @async begin
        try
            while true
                msg = read_message(conn)
                msg === nothing && break
                if haskey(msg, "progress")
                    handler = Base.@lock w.lock get(w.handlers, msg["id"], nothing)
                    handler === nothing || try
                        handler(msg["progress"], msg["partial"])
                    catch
                    end
                    continue
                end
                Base.@lock w.lock delete!(w.handlers, msg["id"])
                ch = Base.@lock w.lock pop!(w.pending, msg["id"], nothing)
                ch === nothing || (isready(ch) || put!(ch, msg))
            end
        catch
        end
        Base.@lock w.lock begin
            w.conn === conn && stop_worker!(w)
        end
    end
    return w
end

worker_running(w::WorkerClient) = w.process !== nothing && process_running(w.process) && w.served < w.limit

function call_worker(w::WorkerClient, method::String, params; timeout = 600, progress = nothing)
    ch = Channel{Any}(4)
    local id
    Base.@lock w.lock begin
        if w.process === nothing || !process_running(w.process) || w.served >= w.limit
            w.process === nothing || stop_worker!(w)
            start_worker!(w)
        end
        w.next += 1
        w.served += 1
        id = w.next
        w.pending[id] = ch
        progress === nothing || (w.handlers[id] = progress)
        write_message(w.conn, ReentrantLock(), Dict{String,Any}("id" => id, "method" => method, "params" => params))
    end
    msg = await_response(ch, timeout)
    if msg === nothing
        Base.@lock w.lock stop_worker!(w)
        error("the analysis worker did not answer $method within $timeout seconds")
    end
    haskey(msg, "error") && error(msg["error"]["message"])
    return msg["result"]
end

function lean_command()
    lake = Sys.which("lake")
    if lake === nothing
        candidate = joinpath(get(ENV, "ELAN_HOME", joinpath(homedir(), ".elan")), "bin", "lake")
        isfile(candidate) && (lake = candidate)
    end
    return lake
end

function dynlib_flags()
    lib = joinpath(ROOT, ".lake", "build", "lib", "libvjl_Vjl." * Base.Libc.Libdl.dlext)
    return isfile(lib) ? ["--load-dynlib=" * lib] : String[]
end

const LEAN_ENV = Ref{Any}(nothing)

function lean_environment(lake)
    stamp = [(f, isfile(joinpath(ROOT, f)) ? mtime(joinpath(ROOT, f)) : 0.0)
             for f in ("lakefile.toml", "lakefile.lean", "lake-manifest.json", "lean-toolchain")]
    cached = LEAN_ENV[]
    cached !== nothing && cached[1] == (lake, stamp) && return cached[2]
    out = read(Cmd(`$lake env env -0`; dir = ROOT), String)
    env = Dict{String,String}()
    for entry in split(out, '\0'; keepempty = false)
        k = findfirst('=', entry)
        k === nothing || (env[entry[1:k-1]] = entry[k+1:end])
    end
    lean = nothing
    for dir in split(get(env, "PATH", ""), ':'; keepempty = false)
        isfile(joinpath(dir, "lean")) && (lean = joinpath(dir, "lean"); break)
    end
    lean === nothing && error("`lake env` puts no `lean` on the PATH")
    LEAN_ENV[] = ((lake, stamp), (lean, env))
    return lean, env
end

function run_lean_json(text::String; timeout = 120)
    lake = lean_command()
    lake === nothing && return nothing, "Lean (`lake`) was not found"
    lean, env = lean_environment(lake)
    mktempdir() do dir
        file = joinpath(dir, "VjlEvaluation.lean")
        write(file, text)
        out = IOBuffer()
        cmd = setenv(Cmd(`$lean --json $(dynlib_flags()) $file`; dir = ROOT), env)
        process = run(pipeline(ignorestatus(cmd); stdout = out, stderr = out); wait = false)
        timer = Timer(timeout) do _
            process_running(process) && kill(process)
        end
        wait(process)
        close(timer)
        messages = Dict{Int,Vector{Dict{String,Any}}}()
        other = String[]
        for line in split(String(take!(out)), '\n')
            isempty(strip(line)) && continue
            msg = try
                parse_json(line)
            catch
                push!(other, line)
                continue
            end
            msg isa Dict && haskey(msg, "pos") || continue
            push!(get!(Vector{Dict{String,Any}}, messages, msg["pos"]["line"]), msg)
        end
        return messages, join(other, "\n")
    end
end
