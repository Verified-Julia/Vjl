# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include("client.jl")

const FIXTURES = joinpath(@__DIR__, "fixtures")
const JULIA = joinpath(Sys.BINDIR, Base.julia_exename())
const LEAN = !("--no-lean" in ARGS)

fake = [JULIA, "--project=$(joinpath(ROOT, "lsp"))", "--startup-file=no", joinpath(@__DIR__, "fake_server.jl")]
c = start_client(addenv(`$(joinpath(ROOT, "bin", "vjl-lsp"))`, "VJL_JULIA" => JULIA))
capabilities = Dict("workspace" => Dict("inlayHint" => Dict("refreshSupport" => true), "codeLens" => Dict("refreshSupport" => true),
                                        "applyEdit" => true),
                    "window" => Dict("showDocument" => Dict("support" => true), "workDoneProgress" => true))
init = call(c, "initialize", Dict("processId" => getpid(), "rootUri" => L.path_uri(ROOT), "capabilities" => capabilities,
                                  "initializationOptions" => Dict("juliaLanguageServer" => fake, "leanServer" => LEAN ? nothing : false)))
caps = init["capabilities"]
check(caps["hoverProvider"] == true && "@" in caps["completionProvider"]["triggerCharacters"], "initialize: VJL capabilities")
check("(" in caps["completionProvider"]["triggerCharacters"], "initialize: merges the Julia server's trigger characters")
check("vjl.evaluate" in caps["executeCommandProvider"]["commands"], "initialize: VJL commands")
check(init["vjl"]["julia"] == true, "initialize: the Julia server runs")
LEAN && check(init["vjl"]["lean"] == true && haskey(caps, "semanticTokensProvider"), "initialize: the Lean server runs and its capabilities are merged")
send_note(c, "initialized", Dict())

source = joinpath(FIXTURES, "LspFixture.jl")
text = read(source, String)
uri = open_document(c, source, "julia")
diags = wait_until(c, "diagnostics of LspFixture.jl"; timeout = 300) do
    d = diagnostics_for(c, uri)
    progress = [n["params"] for n in c.notifications if n["method"] == "\$/progress"]
    tokens = [p["token"] for p in progress if get(p["value"], "title", "") == "VJL: evaluating the #> lines"]
    done = any(p -> p["token"] in tokens && p["value"]["kind"] == "end", progress)
    d !== nothing && any(x -> get(x, "source", "") == "fake", d) && done ? d : nothing
end
check(!any(x -> get(x, "source", "") == "vjl", diags), "diagnostics: a supported program has no VJL diagnostics", string(diags))
check(any(x -> x["message"] == "fake diagnostic", diags), "diagnostics: the Julia server's diagnostics are kept")

colors = call(c, "textDocument/documentColor", Dict("textDocument" => Dict("uri" => uri)))
check(colors === nothing, "requests: a method the Julia server does not offer is not forwarded to it", string(colors))

h = call(c, "textDocument/hover", text_position(uri, locate(text, "function add")[1], 10))
t = hover_text(h)
check(occursin("fake hover", t), "hover: merges the Julia server's hover", t)
check(occursin("add.ensures", t) && occursin("result = (a + b)", t) && !occursin("Vjl.Contract.present", t), "hover: the generated Lean of a contract", t)
check(occursin("The sum of two machine integers", t), "hover: the docstring", t)
check(occursin("contract holds", t) || occursin("add(2, 3)", t), "hover: examples from #> lines", t)

h = call(c, "textDocument/hover", text_position(uri, locate(text, "@ensures")...))
check(occursin("Postcondition", hover_text(h)), "hover: contract macros from README", hover_text(h))

line, col = locate(text, "bit(x, 0)")
t = hover_text(call(c, "textDocument/hover", text_position(uri, line, col + 1)))
check(occursin("two's complement", t), "hover: VJL.Spec vocabulary", t)

line, col = locate(text, "s += i")
t = hover_text(call(c, "textDocument/hover", text_position(uri, line, col)))
check(occursin("s::Int64", t), "hover: inferred type of a variable", t)

line, col = locate(text, "triangle(n)")
t = hover_text(call(c, "textDocument/hover", text_position(uri, line, col + 2)))
check(occursin("Specs.triangle", t) && occursin("@spec", t), "hover: a @spec function's Lean meaning", t)

defs = call(c, "textDocument/definition", text_position(uri, line, col + 2))
check(any(d -> d["uri"] == uri && d["range"]["start"]["line"] == locate(text, "@spec function triangle")[1], defs),
      "definition: a @spec function called in a contract", string(defs))
check(any(d -> d["uri"] == "file:///fake.jl", defs), "definition: the Julia server's locations, converted from links")

line, col = locate(text, "    s = 0")
items = call(c, "textDocument/completion", text_position(uri, line, 4))["items"]
labels = [i["label"] for i in items]
check("@invariant" in labels && "triangle" in labels && "loop invariant" in labels, "completion: contract vocabulary, snippets and @spec functions")
check("fake_item" in labels, "completion: merges the Julia server's items")
resolved = call(c, "completionItem/resolve", items[findfirst(==("fake_item"), labels)])
check(occursin("data 7", get(resolved, "detail", "")), "completion: resolve goes to the server that made the item", string(resolved))

hints = call(c, "textDocument/inlayHint", Dict("textDocument" => Dict("uri" => uri),
                                                 "range" => Dict("start" => position(0, 0), "end" => position(200, 0))))
labels = [h["label"] for h in hints]
check("::Int64" in labels, "inlay hints: inferred types of locals", string(labels))
check(any(l -> occursin("→ 10", l) && occursin("Julia = Lean", l), labels), "inlay hints: #> triangle(4) agrees", string(labels))
check(any(l -> occursin("→ 5", l) && occursin("contract holds", l), labels), "inlay hints: #> add(2, 3) meets the contract", string(labels))
check(any(l -> occursin("violated", l) && occursin("disagree", l), labels), "inlay hints: #> add(typemax(Int64), 1) wraps in Julia, not in the contract", string(labels))
check(any(l -> occursin("→ 1", l) && occursin("Julia = Lean", l), labels), "inlay hints: #> low_bit(7) through VJL.Spec.bit", string(labels))

lenses = call(c, "textDocument/codeLens", Dict("textDocument" => Dict("uri" => uri)))
titles = [l["command"]["title"] for l in lenses]
check(any(startswith("▶ Evaluate triangle("), titles) && any(startswith("▶ Check contract on add("), titles) &&
      "Generated Lean" in titles, "code lens: evaluate, check and generated Lean", string(titles))
lens = lenses[findfirst(l -> startswith(l["command"]["title"], "▶ Check contract on add("), lenses)]["command"]
args = lens["arguments"][1]
check(lens["command"] == "vjl.evaluate" && args["signature"] == "add(a::Int64, b::Int64)" && args["prompt"] == true &&
      !haskey(args, "expression") && args["line"] == locate(text, "function add(")[1] && args["clauses"] == ["result == a + b"],
      "code lens: asks for a call of the function's own signature, inventing no arguments", string(args))

r = call(c, "workspace/executeCommand", Dict("command" => "vjl.evaluate", "arguments" => [Dict("uri" => uri, "expression" => "triangle(-2)")]))
check(r["verdict"] == "agree" && occursin("0", r["text"]), "command: evaluate a @spec function", r["text"])
r = call(c, "workspace/executeCommand", Dict("command" => "vjl.evaluate", "arguments" => [Dict("uri" => uri, "expression" => "sumto(3)")]))
check(r["verdict"] == "contract holds" && occursin("6", r["text"]), "command: check a contract on inputs", r["text"])
check(any(row -> get(row, "source", "") == "result == triangle(n)", r["rows"]), "command: contract clauses as written in the source",
      string([get(row, "source", "") for row in r["rows"]]))
t = r["table"][findfirst(row -> row["label"] == "ensures 1", r["table"])]
m = call(c, "workspace/executeCommand", Dict("command" => "vjl.evaluate", "arguments" => [Dict("uri" => uri, "expression" => "add(0x1, 0x2)")]))
check(m["verdict"] == "not run: no method of the function takes these arguments", "command: a call with no matching method is not a contract that holds", m["verdict"])
check(t["source"] == "result == triangle(n)" && t["julia"] == "true" && t["lean"] == "some true" && t["mark"] == "✓",
      "command: the evaluation as a table of clauses, Julia and Lean values", string(r["table"]))
r = call(c, "workspace/executeCommand", Dict("command" => "vjl.evaluate", "arguments" => [Dict("uri" => uri, "expression" => "sumto(2000)")]))
check(r["verdict"] == "precondition not met", "command: an input outside @requires", r["text"])
r = call(c, "workspace/executeCommand", Dict("command" => "vjl.evaluate", "arguments" => [Dict("uri" => uri, "expression" => "[1, 2][3]")]))
check(r["verdict"] == "undefined", "command: an undefined expression", r["text"])

r = call(c, "workspace/executeCommand", Dict("command" => "vjl.addExample", "arguments" => [Dict("uri" => uri, "expression" => "add(0, 0)", "name" => "add")]))
add_end = locate(text, "return a + b")[1] + 1
check(r["applied"] == true && r["line"] == add_end + 1 && r["selection"]["start"] == position(add_end + 1, 7) &&
      r["selection"]["end"] == position(add_end + 1, 11), "command: add a #> line under a function, its arguments selected", string(r))
shown = c.requests[findlast(m -> m["method"] == "window/showDocument", c.requests)]
check(shown["params"]["selection"] == r["selection"], "command: moves the cursor to the new #> line")
edit = r["edit"]["changes"][uri][1]
send_note(c, "textDocument/didChange", Dict("textDocument" => Dict("uri" => uri, "version" => 2),
                                           "contentChanges" => [Dict("range" => edit["range"], "text" => edit["newText"])]))
example = nothing
deadline = time() + 300
while example === nothing && time() < deadline
    hs = call(c, "textDocument/inlayHint", Dict("textDocument" => Dict("uri" => uri), "range" => Dict("start" => position(add_end + 1, 0), "end" => position(add_end + 2, 0))))
    k = findfirst(h -> h["position"]["line"] == add_end + 1, hs)
    k === nothing ? sleep(0.5) : (global example = hs[k]["label"])
end
example === nothing && error("FAILED: the new #> line was not evaluated within 300 s")
check(occursin("→ 0", example) && occursin("contract holds", example), "#> lines: evaluated as you type", example)
check(any(n -> n["method"] == "\$/progress" && get(n["params"]["value"], "title", "") == "VJL: evaluating the #> lines", c.notifications) &&
      any(m -> m["method"] == "window/workDoneProgress/create", c.requests), "progress: evaluation reports its progress")
reports = [n["params"]["value"] for n in c.notifications if n["method"] == "\$/progress" && get(n["params"]["value"], "kind", "") == "report"]
stages = [r["message"] for r in reports]
check(all(m -> m in stages, ("loading the program", "inferring the types", "translating the contracts to Lean", "generating the Lean module")) &&
      issorted([r["percentage"] for r in reports if r["message"] in ("loading the program", "inferring the types", "translating the contracts to Lean", "generating the Lean module", "summarising the functions")]),
      "progress: the first analysis reports each stage with a growing percentage", string(stages))
again = call(c, "workspace/executeCommand", Dict("command" => "vjl.addExample", "arguments" => [Dict("uri" => uri, "expression" => "add(0, 0)", "name" => "add")]))
check(again["line"] == add_end + 1 && again["edit"] === nothing, "command: an existing #> line is selected, not added again", string(again))
send_note(c, "textDocument/didChange", Dict("textDocument" => Dict("uri" => uri, "version" => 3), "contentChanges" => [Dict("text" => text)]))

line = locate(text, "@spec low_bit")[1]
actions = call(c, "textDocument/codeAction", Dict("textDocument" => Dict("uri" => uri),
                                                  "range" => Dict("start" => position(line, 6), "end" => position(line, 13)),
                                                  "context" => Dict("diagnostics" => [])))
check(any(a -> occursin("evaluate `low_bit`", a["title"]), actions), "code action: evaluate a selection", string([a["title"] for a in actions]))

r = call(c, "workspace/executeCommand", Dict("command" => "vjl.showGenerated", "arguments" => [Dict("uri" => uri)]))
check(isfile(r["path"]) && occursin("def Claims", read(r["path"], String)), "command: write and show the generated module")
check(any(m -> m["method"] == "window/showDocument", c.requests), "command: asks the editor to open it")
for command in ("vjl.verify", "vjl.check")
    r = call(c, "workspace/executeCommand", Dict("command" => command, "arguments" => [Dict("uri" => uri)]); timeout = 900)
    check(occursin(r"^(verified|rejected|ok|the proof)", r["headline"]), "command: $command runs bin/vjl and reports its verdict", r["output"])
end
check(any(n -> n["method"] == "\$/progress" && startswith(get(n["params"]["value"], "title", ""), "VJL: verify"), c.notifications),
      "progress: verify reports its progress")
r = call(c, "workspace/executeCommand", Dict("command" => "vjl.verify", "arguments" => [Dict("uri" => uri)], "workDoneToken" => "client-token"); timeout = 900)
mine = [n["params"]["value"] for n in c.notifications if n["method"] == "\$/progress" && n["params"]["token"] == "client-token"]
messages = [get(v, "message", "") for v in mine if v["kind"] == "report"]
check(!isempty(mine) && mine[1]["kind"] == "begin" && mine[end]["kind"] == "end" &&
      all(m -> m in messages, ("translating the contracts", "preparing Lean", "elaborating the proof")) && issorted([v["percentage"] for v in mine if v["kind"] == "report"]),
      "progress: verify reports each stage on the client's token", string(messages))
check(!occursin("vjl timing", r["output"]) && occursin(r"^(verified|rejected)", r["headline"]), "command: the stage lines stay out of the report", r["output"])

bad = joinpath(FIXTURES, "LspUnsupported.jl")
badtext = read(bad, String)
baduri = open_document(c, bad, "julia")
d = wait_until(c, "diagnostics of LspUnsupported.jl") do
    d = diagnostics_for(c, baduri)
    d !== nothing && any(x -> get(x, "source", "") == "vjl", d) ? d : nothing
end
v = d[findfirst(x -> get(x, "source", "") == "vjl", d)]
line, col = locate(badtext, "undefined_name")
check(occursin("undefined_name", v["message"]) && v["range"]["start"]["line"] == line, "diagnostics: an unsupported contract at its clause", string(v))

edit_line = locate(text, "#> low_bit(7)")[1]
send_note(c, "textDocument/didChange", Dict("textDocument" => Dict("uri" => uri, "version" => 4),
    "contentChanges" => [Dict("range" => Dict("start" => position(edit_line, 0), "end" => position(edit_line, 0)), "text" => "function broken(x::Int64)\n    @ensures result == nosuch(x)\n    return x\nend\n")]))
d = wait_until(c, "diagnostics after an edit") do
    d = diagnostics_for(c, uri)
    d !== nothing && any(x -> get(x, "source", "") == "vjl", d) ? d : nothing
end
v = d[findfirst(x -> get(x, "source", "") == "vjl", d)]
check(occursin("nosuch", v["message"]) && v["range"]["start"]["line"] == edit_line + 1, "diagnostics: follow unsaved edits", string(v))
send_note(c, "textDocument/didChange", Dict("textDocument" => Dict("uri" => uri, "version" => 5), "contentChanges" => [Dict("text" => text)]))

package = joinpath(mktempdir(), "Combinat")
cp(joinpath(ROOT, "examples", "packages", "Combinat"), package)
rm(joinpath(package, "Manifest.toml"); force = true)
manifest = joinpath(package, "Project.toml")
write(manifest, replace(read(manifest, String), "path = \"../../../contracts\"" => "path = \"$(joinpath(ROOT, "contracts"))\""))
counting = joinpath(package, "src", "counting.jl")
original_counting = read(counting, String)
write(counting, replace(original_counting, "@ensures result == n * (n + 1) ÷ 2" => "@ensures result == nosuch_in_package(n)"))
packageenv = filter(p -> !(first(p) in ("JULIA_PROJECT", "JULIA_LOAD_PATH")), ENV)
run(setenv(`$JULIA --startup-file=no --project=$package -e "using Pkg; Pkg.instantiate()"`, packageenv))
curi = open_document(c, counting, "julia")
d = wait_until(c, "diagnostics of a file in a package"; timeout = 600) do
    d = diagnostics_for(c, curi)
    d !== nothing && any(x -> get(x, "source", "") == "vjl", d) ? d : nothing
end
v = d[findfirst(x -> get(x, "source", "") == "vjl", d)]
check(occursin("nosuch_in_package", v["message"]), "diagnostics: a file of a package with vjl/ is compiled in package mode", string(v))
write(counting, original_counting)
r = call(c, "workspace/executeCommand", Dict("command" => "vjl.evaluate", "arguments" => [Dict("uri" => curi, "expression" => "triangular(4)")]); timeout = 900)
check(r["verdict"] == "contract holds" && occursin("10", r["text"]), "command: evaluate a call of a package function in the package's environment", r["text"])
t = r["table"][findfirst(row -> row["label"] == "ensures 1", r["table"])]
LEAN && check(t["lean"] == "some true",
              "command: after a source of the package changes, the evaluation loads the package again", string(r["table"]))

search = joinpath(package, "src", "search.jl")
searchtext = read(search, String)
searchproof = joinpath(package, "vjl", "search.lean")
write(searchproof, replace(read(searchproof, String), "import Vjl.Proof.Logic.Verify\n" => "import Vjl.Proof.Logic.Verify\nimport Combinat.Laws\n"; count = 1))
searchprooftext = read(searchproof, String)
generated = joinpath(ROOT, ".lake", "gen", "Gen", "Combinat", "search.lean")
rm(generated; force = true)
suri = open_document(c, searchproof, "lean4")
line, col = locate(searchprooftext, "count_below.loop1.post(c).1")
t = hover_text(call(c, "textDocument/hover", text_position(suri, line, col + 3); timeout = 900))
ensures = locate(searchtext, "@ensures result == below")[1]
check(occursin("count_below", t) && occursin("From search.jl:$(ensures + 1)", t),
      "package proof: a goal of vjl/search.lean is described by the @ensures of src/search.jl", t)
defs = call(c, "textDocument/definition", text_position(suri, line, col + 3))
check(any(d -> d["uri"] == L.path_uri(search) && d["range"]["start"]["line"] == ensures, defs),
      "package proof: definition of a goal is its clause in the package's source", string(defs))
line, col = locate(searchprooftext, "count_below.loop1.inv.loop1.7")
t = hover_text(call(c, "textDocument/hover", text_position(suri, line, col + 3)))
loop = locate(searchtext, "for i in 1:length(v)"; occurrence = 2)[1]
check(occursin(r"From search.jl:(\d+)", t) && parse(Int, match(r"From search.jl:(\d+)", t)[1]) in (loop + 1, loop + 2),
      "package proof: a loop goal is described by its loop in the package's source", t)
LEAN && check(wait_until(() -> isfile(generated) || nothing, c, "the generated module of a package file"; timeout = 600) === true,
              "package proof: Gen.Combinat.search is written for the Lean server")
if LEAN
    wait_until(c, "Lean to finish vjl/search.lean"; timeout = 1800) do
        any(n -> n["method"] == "\$/lean/fileProgress" && n["params"]["textDocument"]["uri"] == suri &&
                 isempty(n["params"]["processing"]), c.notifications) || nothing
    end
    sleep(5)
    errors = filter(x -> get(x, "severity", 0) == 1, something(diagnostics_for(c, suri), []))
    check(occursin("import Combinat.Laws", searchprooftext) && isempty(errors),
          "package proof: Lean imports Combinat.Laws, a sibling module in vjl/, without errors", string(errors))
end

if LEAN
    proof = joinpath(FIXTURES, "LspFixture.lean")
    prooftext = read(proof, String)
    puri = open_document(c, proof, "lean4")
    d = wait_until(c, "goals after vjl_verify"; timeout = 900) do
        d = diagnostics_for(c, puri)
        d !== nothing && any(x -> get(x, "source", "") == "vjl", d) ? d : nothing
    end
    v = d[findfirst(x -> get(x, "source", "") == "vjl", d)]
    check(occursin("«add.entry.overflow.add(a,b)»", v["message"]) && occursin("without a case", v["message"]),
          "Lean: remaining goals after vjl_verify", v["message"])
    goals = call(c, "workspace/executeCommand", Dict("command" => "vjl.goals", "arguments" => [Dict("uri" => puri)]))
    g = goals[findfirst(g -> g["name"] == "add.entry.overflow.add(a,b)", goals)]
    check(g["line"] == locate(text, "return a + b")[1] + 1 && g["kind"] == "overflow", "Lean: goals carry their Julia line", string(g))

    line, col = locate(prooftext, "vjl_verify")
    t = hover_text(call(c, "textDocument/hover", text_position(puri, line, col + 3)))
    check(occursin("Prove `Claims`", t), "Lean: tactic hover from README", t)

    actions = call(c, "textDocument/codeAction", Dict("textDocument" => Dict("uri" => puri),
                                                      "range" => Dict("start" => position(0, 0), "end" => position(0, 0)),
                                                      "context" => Dict("diagnostics" => [])))
    titles = [a["title"] for a in actions]
    check(any(t -> occursin("vjl_loop template for sumto.loop1", t), titles), "Lean: code action for a loop template", string(titles))
    check(any(t -> occursin("case stubs for $(length(goals)) open goals", t), titles), "Lean: code action for case stubs", string(titles))

    items = call(c, "textDocument/completion", text_position(puri, line + 1, 2))["items"]
    labels = [i["label"] for i in items]
    check("vjl_loop sumto.loop1" in labels && "case «add.entry.overflow.add(a,b)»" in labels && "vjl_lia" in labels,
          "Lean: completion of loop templates, open goals and tactics", string(labels[1:min(end, 40)]))

    lenses = call(c, "textDocument/codeLens", Dict("textDocument" => Dict("uri" => puri)))
    check(any(l -> occursin("without a case", l["command"]["title"]), lenses), "Lean: code lens with the goal count")

    r = call(c, "workspace/executeCommand", Dict("command" => "vjl.insertCases", "arguments" => [Dict("uri" => puri)]))
    check(r["count"] == length(goals) && any(m -> m["method"] == "workspace/applyEdit", c.requests), "Lean: insert case stubs")
    edit = r["edit"]["changes"][puri][1]
    lines = split(prooftext, '\n')
    newtext = join(lines[1:edit["range"]["start"]["line"]], '\n') * "\n" * edit["newText"] * join(lines[edit["range"]["start"]["line"]+1:end], '\n')
    send_note(c, "textDocument/didChange", Dict("textDocument" => Dict("uri" => puri, "version" => 2), "contentChanges" => [Dict("text" => newtext)]))
    line, col = locate(newtext, "add.entry.overflow.add(a,b)")
    t = hover_text(call(c, "textDocument/hover", text_position(puri, line, col + 3)))
    check(occursin("Signed machine arithmetic does not wrap", t) && occursin("return a + b", t), "Lean: hover on a goal name", t)
    defs = call(c, "textDocument/definition", text_position(puri, line, col + 3))
    check(any(d -> d["uri"] == uri && d["range"]["start"]["line"] == locate(text, "return a + b")[1], defs),
          "Lean: definition of a goal name is its Julia statement", string(defs))
end

popups = [n["params"]["message"] for n in c.notifications if n["method"] == "window/showMessage"]
check(isempty(popups), "no notification pop-ups", string(popups))
call(c, "shutdown", nothing)
send_note(c, "exit", nothing)
deadline = time() + 30
while process_running(c.process) && time() < deadline
    sleep(0.2)
end
check(!process_running(c.process) && c.process.exitcode == 0, "shutdown and exit")
println("all protocol checks passed")
