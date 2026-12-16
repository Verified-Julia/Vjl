# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function read_message(io::IO)
    length = -1
    while true
        eof(io) && return nothing
        line = readline(io; keep = false)
        line = rstrip(line, '\r')
        isempty(line) && length >= 0 && break
        isempty(line) && continue
        parts = split(line, ':'; limit = 2)
        if Base.length(parts) == 2 && lowercase(strip(parts[1])) == "content-length"
            length = parse(Int, strip(parts[2]))
        end
    end
    body = read(io, length)
    Base.length(body) == length || return nothing
    return parse_json(String(body))
end

function write_message(io::IO, lock::ReentrantLock, msg)
    body = json(msg)
    Base.@lock lock begin
        write(io, "Content-Length: $(ncodeunits(body))\r\n\r\n", body)
        flush(io)
    end
    return nothing
end

mutable struct Endpoint
    name::String
    process::Union{Nothing,Base.Process}
    input::IO
    output::IO
    lock::ReentrantLock
    next::Int
    pending::Dict{Any,Channel{Any}}
    alive::Bool
    capabilities::Dict{String,Any}
end

Endpoint(name, process, input, output) =
    Endpoint(name, process, input, output, ReentrantLock(), 0, Dict{Any,Channel{Any}}(), true, Dict{String,Any}())

function spawn_endpoint(name::String, cmd::Cmd)
    process = open(pipeline(cmd; stderr = stderr), "r+")
    return Endpoint(name, process, process.in, process.out)
end

send(ep::Endpoint, msg) = ep.alive && write_message(ep.input, ep.lock, msg)

function next_id!(ep::Endpoint)
    Base.@lock ep.lock begin
        ep.next += 1
        return ep.next
    end
end

function start_request(ep::Endpoint, method::String, params)
    id = next_id!(ep)
    ch = Channel{Any}(4)
    Base.@lock ep.lock ep.pending[id] = ch
    if !ep.alive
        put!(ch, Dict{String,Any}("id" => id, "error" => Dict("code" => -32803, "message" => "$(ep.name) is not running")))
        return id, ch
    end
    send(ep, Dict{String,Any}("jsonrpc" => "2.0", "id" => id, "method" => method, "params" => params))
    return id, ch
end

function await_response(ch::Channel, timeout::Real)
    timer = Timer(timeout) do _
        isready(ch) || put!(ch, nothing)
    end
    try
        return take!(ch)
    finally
        close(timer)
    end
end

function request(ep::Endpoint, method::String, params; timeout::Real = 30)
    _, ch = start_request(ep, method, params)
    return await_response(ch, timeout)
end

notify(ep::Endpoint, method::String, params) =
    send(ep, Dict{String,Any}("jsonrpc" => "2.0", "method" => method, "params" => params))

function deliver_response!(ep::Endpoint, msg)
    ch = Base.@lock ep.lock pop!(ep.pending, msg["id"], nothing)
    ch === nothing || (isready(ch) || put!(ch, msg))
end

function listen_endpoint(handler, ep::Endpoint)
    try
        while true
            msg = read_message(ep.output)
            msg === nothing && break
            msg isa Dict || continue
            if haskey(msg, "id") && !haskey(msg, "method")
                deliver_response!(ep, msg)
            else
                handler(ep, msg)
            end
        end
    catch e
        e isa EOFError || e isa Base.IOError || @error "reading from $(ep.name) failed" exception = (e, catch_backtrace())
    finally
        ep.alive = false
        for (id, ch) in Base.@lock ep.lock collect(ep.pending)
            isready(ch) || put!(ch, Dict{String,Any}("id" => id, "error" => Dict("code" => -32803, "message" => "$(ep.name) stopped")))
        end
    end
end

function stop_endpoint(ep::Endpoint)
    ep.alive = false
    p = ep.process
    p === nothing && return
    try
        close(ep.input)
    catch
    end
    timedwait(() -> !process_running(p), 5.0) === :ok || kill(p)
end
