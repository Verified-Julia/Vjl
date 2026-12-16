# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include("client.jl")

const JULIA = joinpath(Sys.BINDIR, Base.julia_exename())

function poll(f, c, what; timeout = 300)
    deadline = time() + timeout
    while true
        found = f()
        found === nothing || return found
        time() > deadline && error("timed out waiting for $what")
        process_running(c.process) || error("the server exited while waiting for $what")
        sleep(2)
    end
end

dir = mktempdir()
source = joinpath(dir, "LspJuliaServer.jl")
write(source, """
function total(v::Vector{Int64})
    @requires length(v) <= 100 && all(k -> 0 <= v[k] <= 1000, 1:length(v))
    @ensures result >= 0
    s = 0
    for x in v
        s += x
    end
    return length(v) + s
end
""")
text = read(source, String)

c = start_client(addenv(`$(joinpath(ROOT, "bin", "vjl-lsp"))`, "VJL_JULIA" => JULIA))
init = call(c, "initialize", Dict("processId" => getpid(), "rootUri" => L.path_uri(dir), "capabilities" => Dict(),
                                  "initializationOptions" => Dict("leanServer" => false)); timeout = 600)
check(init["vjl"]["julia"] == true && init["vjl"]["lean"] == false, "initialize: LanguageServer.jl runs, Lean does not")
send_note(c, "initialized", Dict())
uri = open_document(c, source, "julia")

line, col = locate(text, "length(v) + s")
t = poll(c, "a hover from both servers"; timeout = 600) do
    h = call(c, "textDocument/hover", text_position(uri, line, col + 2))
    t = hover_text(h)
    occursin("number of elements", lowercase(t)) && occursin("length(::Vector{Int64})::Int64", t) ? t : nothing
end
check(true, "hover: LanguageServer.jl's documentation with VJL's inferred types", t)

seen = Ref{Any}(nothing)
items = try
    poll(c, "completion from both servers"; timeout = 60) do
        r = call(c, "textDocument/completion", text_position(uri, line, col + 6))
        seen[] = r
        labels = [i["label"] for i in r["items"]]
        "length" in labels && "@invariant" in labels ? labels : nothing
    end
catch
    error("completion: " * first(L.json([i for i in seen[]["items"] if get(something(get(i, "data", nothing), Dict()), "vjl-origin", "") != "vjl"]), 3000))
end
check(true, "completion: LanguageServer.jl's items with VJL's")

d = wait_until(c, "diagnostics from LanguageServer.jl") do
    msg = findlast(m -> m["method"] == "textDocument/publishDiagnostics" && m["params"]["uri"] == uri, c.notifications)
    msg === nothing ? nothing : c.notifications[msg]["params"]["diagnostics"]
end
check(!any(x -> get(x, "source", "") == "vjl", d), "diagnostics: published for the document", string(d))

call(c, "shutdown", nothing; timeout = 60)
send_note(c, "exit", nothing)
deadline = time() + 30
while process_running(c.process) && time() < deadline
    sleep(0.2)
end
check(!process_running(c.process), "shutdown and exit")
println("all LanguageServer.jl checks passed")
