# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJLLanguageServer
const L = VJLLanguageServer

function reply(id, result)
    L.write_message(stdout, LOCK, Dict("jsonrpc" => "2.0", "id" => id, "result" => result))
end

const LOCK = ReentrantLock()

while true
    msg = L.read_message(stdin)
    msg === nothing && break
    method = get(msg, "method", "")
    id = get(msg, "id", nothing)
    if method == "initialize"
        reply(id, Dict("capabilities" => Dict("hoverProvider" => true, "textDocumentSync" => 2,
                                              "completionProvider" => Dict("triggerCharacters" => ["("], "resolveProvider" => true),
                                              "definitionProvider" => true)))
    elseif method == "textDocument/hover"
        reply(id, Dict("contents" => Dict("kind" => "markdown", "value" => "fake hover")))
    elseif method == "textDocument/completion"
        reply(id, [Dict("label" => "fake_item", "data" => 7)])
    elseif method == "completionItem/resolve"
        item = msg["params"]
        item["detail"] = "resolved by fake with data $(get(item, "data", nothing))"
        reply(id, item)
    elseif method == "textDocument/definition"
        reply(id, [Dict("targetUri" => "file:///fake.jl", "targetRange" => Dict("start" => Dict("line" => 0, "character" => 0), "end" => Dict("line" => 0, "character" => 1)),
                        "targetSelectionRange" => Dict("start" => Dict("line" => 0, "character" => 0), "end" => Dict("line" => 0, "character" => 1)))])
    elseif method == "textDocument/didOpen"
        uri = msg["params"]["textDocument"]["uri"]
        L.write_message(stdout, LOCK, Dict("jsonrpc" => "2.0", "method" => "textDocument/publishDiagnostics",
            "params" => Dict("uri" => uri, "diagnostics" => [Dict("range" => Dict("start" => Dict("line" => 0, "character" => 0), "end" => Dict("line" => 0, "character" => 1)),
                                                                  "message" => "fake diagnostic", "source" => "fake")])))
    elseif method == "textDocument/documentColor"
        L.write_message(stdout, LOCK, Dict("jsonrpc" => "2.0", "id" => id, "error" => Dict("code" => -32601, "message" => "Unknown method $method.")))
    elseif method == "shutdown"
        reply(id, nothing)
    elseif method == "exit"
        break
    elseif id !== nothing
        reply(id, nothing)
    end
end
