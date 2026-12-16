# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJLLanguageServer
const L = VJLLanguageServer

const ROOT = L.ROOT

mutable struct TestClient
    process::Base.Process
    lock::ReentrantLock
    next::Int
    pending::Dict{Any,Channel{Any}}
    notifications::Vector{Dict{String,Any}}
    requests::Vector{Dict{String,Any}}
end

function start_client(cmd::Cmd)
    process = open(pipeline(cmd; stderr = stderr), "r+")
    c = TestClient(process, ReentrantLock(), 0, Dict{Any,Channel{Any}}(), Dict{String,Any}[], Dict{String,Any}[])
    @async try
        while true
            msg = L.read_message(process.out)
            msg === nothing && break
            if haskey(msg, "id") && !haskey(msg, "method")
                ch = lock(() -> pop!(c.pending, msg["id"], nothing), c.lock)
                ch === nothing || put!(ch, msg)
            elseif haskey(msg, "id")
                lock(() -> push!(c.requests, msg), c.lock)
                result = msg["method"] == "workspace/applyEdit" ? Dict("applied" => true) :
                         msg["method"] == "workspace/configuration" ? fill(nothing, length(msg["params"]["items"])) : nothing
                L.write_message(process.in, c.lock, Dict("jsonrpc" => "2.0", "id" => msg["id"], "result" => result))
            else
                lock(() -> push!(c.notifications, msg), c.lock)
            end
        end
    catch e
        e isa EOFError || e isa Base.IOError || @error "client reader" exception = (e, catch_backtrace())
    end
    return c
end

function call(c::TestClient, method, params; timeout = 300)
    ch = Channel{Any}(1)
    id = lock(c.lock) do
        c.next += 1
        c.pending[c.next] = ch
        c.next
    end
    L.write_message(c.process.in, c.lock, Dict("jsonrpc" => "2.0", "id" => id, "method" => method, "params" => params))
    msg = L.await_response(ch, timeout)
    msg === nothing && error("no response to $method within $timeout s")
    haskey(msg, "error") && error("$method failed: $(msg["error"])")
    return msg["result"]
end

send_note(c::TestClient, method, params) =
    L.write_message(c.process.in, c.lock, Dict("jsonrpc" => "2.0", "method" => method, "params" => params))

function wait_until(f, c::TestClient, what; timeout = 300)
    deadline = time() + timeout
    while true
        found = lock(() -> f(), c.lock)
        found === nothing || found === false || return found
        time() > deadline && error("timed out waiting for $what")
        process_running(c.process) || error("the server exited while waiting for $what")
        sleep(0.2)
    end
end

function diagnostics_for(c::TestClient, uri)
    for msg in Iterators.reverse(c.notifications)
        msg["method"] == "textDocument/publishDiagnostics" && msg["params"]["uri"] == uri && return msg["params"]["diagnostics"]
    end
    return nothing
end

position(line, character) = Dict("line" => line, "character" => character)
text_position(uri, line, character) = Dict("textDocument" => Dict("uri" => uri), "position" => position(line, character))

function locate(text, needle; occurrence = 1)
    lines = split(text, '\n')
    seen = 0
    for (k, line) in enumerate(lines)
        start = 1
        while (r = findnext(needle, line, start)) !== nothing
            seen += 1
            seen == occurrence && return (k - 1, length(line[1:prevind(line, first(r))]))
            start = nextind(line, first(r))
        end
    end
    error("`$needle` not found")
end

hover_text(h) = h === nothing ? "" : L.markdown_of(h["contents"])

function check(condition, what, detail = "")
    condition || error("FAILED: $what\n$detail")
    println("ok  ", what)
end

function open_document(c::TestClient, path, language)
    uri = L.path_uri(path)
    send_note(c, "textDocument/didOpen", Dict("textDocument" => Dict("uri" => uri, "languageId" => language, "version" => 1,
                                                                     "text" => read(path, String))))
    return uri
end
