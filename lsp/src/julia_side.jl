# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function syntax_of(s::Server, doc::Document)
    cached = Base.@lock s.lock get(s.syntax, doc.uri, nothing)
    cached !== nothing && cached[1] == doc.version && return cached[2]
    file = parse_julia(doc.text)
    Base.@lock s.lock s.syntax[doc.uri] = (doc.version, file)
    return file
end

function analysis_state(s::Server, uri)
    Base.@lock s.lock get!(() -> AnalysisState(-1, nothing, ReentrantLock(), "", nothing, ""), s.analyses, uri)
end

const ANNOTATIONS = ("requires", "ensures", "spec", "library", "model", "instance")

is_program(file::JuliaFile) = !isempty(file.directives) || any(m -> m[1] in ANNOTATIONS, file.macros)

function analysis_for(s::Server, doc::Document; wait::Bool = true)
    is_program(syntax_of(s, doc)) || return nothing
    st = analysis_state(s, doc.uri)
    st.version == doc.version && st.result !== nothing && return st.result
    wait || return st.result
    Base.@lock st.lock begin
        st.version == doc.version && st.result !== nothing && return st.result
        version, text = doc.version, doc.text
        params = Dict{String,Any}("path" => doc.path, "text" => text)
        result = if st.result === nothing
            with_progress(s, "VJL: analysing $(basename(doc.path))"; report = true) do update
                stage!(s, st, update, worker_running(s.worker) ? "loading the program" : "starting the Julia worker", 2)
                call_worker(s.worker, "analyse", params; progress = (p, partial) -> begin
                    partial === nothing || (st.partial = (version, partial); refresh_hints(s))
                    stage!(s, st, update, p["message"], p["percentage"])
                end)
            end
        else
            call_worker(s.worker, "analyse", params)
        end
        first = st.result === nothing
        st.result, st.version, st.stage = result, version, ""
        first && (refresh_lenses(s); refresh_hints(s))
        return result
    end
end

function stage!(s::Server, st::AnalysisState, update, message, percentage)
    st.stage = message
    update(message, percentage)
    refresh_lenses(s)
end

function refresh_lenses(s::Server)
    capability(s.client_capabilities, "workspace", "codeLens", "refreshSupport") == true &&
        @async client_request(s, "workspace/codeLens/refresh", nothing; timeout = 10)
end

function refresh_hints(s::Server)
    capability(s.client_capabilities, "workspace", "inlayHint", "refreshSupport") == true &&
        @async client_request(s, "workspace/inlayHint/refresh", nothing; timeout = 10)
end

function source_document(s::Server, path::String)
    uri = path_uri(path)
    doc = get(s.docs, uri, nothing)
    doc !== nothing && return doc
    isfile(path) || return nothing
    text = read(path, String)
    return Document(uri, "julia", -Int(hash(text) % UInt32) - 1, text)
end

function schedule_analysis(s::Server, doc::Document; delay = 0.0)
    version = doc.version
    @async try
        delay > 0 && sleep(delay)
        doc.version == version && haskey(s.docs, doc.uri) || return
        result = analysis_for(s, doc)
        doc.version == version || return
        set_diagnostics!(s, doc.uri, "vjl", result === nothing ? Any[] : julia_diagnostics(s, doc, result))
        result === nothing && return
        refresh_evaluations(s, doc)
    catch e
        log_message(s, "vjl-lsp: analysis of $(doc.path) failed: " * sprint(showerror, e); type = 2)
    end
end

function refresh_evaluations(s::Server, doc::Document)
    file = syntax_of(s, doc)
    isempty(file.directives) && (Base.@lock s.lock delete!(s.evaluations, doc.uri); return)
    version = doc.version
    text = doc.text
    expressions = [d.expression for d in file.directives]
    cached = Base.@lock s.lock get(s.evaluations, doc.uri, nothing)
    cached !== nothing && cached[1] == version && [d.expression for d in cached[2]] == expressions && return
    result = with_progress(() -> evaluate_expressions(s, doc.path, text, expressions), s, "VJL: evaluating the #> lines")
    stored = Base.@lock s.lock begin
        cached = get(s.evaluations, doc.uri, nothing)
        newer = cached === nothing || cached[1] <= version
        newer && (s.evaluations[doc.uri] = (version, file.directives, result["items"]))
        newer
    end
    stored || return
    refresh_hints(s)
    refresh_lenses(s)
end

function find_text(text::String, needle::AbstractString, first::Int, last::Int)
    isempty(needle) && return nothing
    last = min(last, ncodeunits(text))
    first > last && return nothing
    window = String(codeunits(text)[first:last])
    r = findfirst(needle, window)
    r === nothing && return nothing
    return (first + Base.first(r) - 1, first + Base.last(r) - 1)
end

function diagnostic_range(doc::Document, file::JuliaFile, d)
    message = d["message"]
    func = d["function"]
    if func === nothing
        m = match(r"^in (?:[\w.]+\.)?([^\s.(]+)\(", message)
        m === nothing || (func = m[1])
    end
    defs = func === nothing ? Definition[] : definitions_named(file, func)
    clause = d["clause"]
    if clause !== nothing && !isempty(defs)
        for def in defs
            clauses = filter(c -> c.kind == clause["kind"], def.clauses)
            k = clause["index"]
            1 <= k <= length(clauses) && return range_of(doc, clauses[k].first, clauses[k].last)
        end
    end
    spans = [m[1] for m in eachmatch(r"`([^`\n]+)`", message)]
    for (start, stop) in (isempty(defs) ? [(1, ncodeunits(doc.text))] : [(def.first, def.last) for def in defs])
        if isempty(defs)
            for def in file.definitions, c in def.clauses
                for span in spans
                    found = find_text(doc.text, span, c.first, c.last)
                    found === nothing || return range_of(doc, found...)
                end
            end
        end
        for span in spans
            found = find_text(doc.text, span, start, stop)
            found === nothing || return range_of(doc, found...)
        end
    end
    m = match(r"(?:^|\s)(\S+\.jl):(\d+)", message)
    if m !== nothing && basename(m[1]) == basename(doc.path)
        return line_range(doc, parse(Int, m[2]) - 1)
    end
    line = d["line"]
    line isa Integer && line >= 1 && return line_range(doc, line - 1)
    isempty(defs) || return range_of(doc, defs[1].name_first, defs[1].name_last)
    return line_range(doc, 0)
end

function julia_diagnostics(s::Server, doc::Document, result)
    file = syntax_of(s, doc)
    out = Any[]
    if s.julia === nothing
        for e in file.errors
            push!(out, Dict{String,Any}("range" => range_of(doc, e.first, max(e.first, e.last)), "severity" => 1,
                                        "source" => "vjl", "message" => e.message))
        end
    end
    for d in result["diagnostics"]
        kind = d["kind"]
        message = kind == "unsupported" ? "VJL cannot translate this program: " * d["message"] :
                  kind == "load" ? d["message"] : "VJL language server: " * d["message"]
        push!(out, Dict{String,Any}("range" => diagnostic_range(doc, file, d), "severity" => kind == "internal" ? 2 : 1,
                                    "source" => "vjl", "code" => kind, "message" => message))
    end
    return out
end

function enclosing_methods(result, file::JuliaFile, doc::Document, offset::Int)
    def = definition_at(file, offset)
    def === nothing && return Any[], nothing
    first_line = position_at(doc, def.first)["line"] + 1
    last_line = position_at(doc, def.last)["line"] + 1
    found = [m for m in result["methods"] if m["file"] == doc.path && first_line <= m["line"] <= last_line && m["name"] == def.name]
    return found, def
end

function contract_markdown(def::Definition, doc::Document)
    lines = String[]
    push!(lines, "```julia")
    push!(lines, (def.kind == "function" ? "function " : "@$(def.kind) function ") * def.signature)
    for c in def.clauses
        c.kind in ("requires", "ensures", "modifies", "decreases") || continue
        push!(lines, "    @" * c.kind * " " * replace(c.expression, r"\s*\n\s*" => " "))
    end
    push!(lines, "```")
    return join(lines, "\n")
end

lean_block(texts) = isempty(texts) ? "" : "```lean\n" * join(texts, "\n\n") * "\n```"

function examples_markdown(s::Server, doc::Document, name)
    cached = Base.@lock s.lock get(s.evaluations, doc.uri, nothing)
    cached === nothing && return ""
    _, directives, items = cached
    lines = String[]
    for (d, item) in zip(directives, items)
        occursin(Regex("\\b" * escape_string(name) * "\\("), d.expression) || continue
        push!(lines, "* `$(d.expression)` " * inlay_label(item))
    end
    return isempty(lines) ? "" : "**Examples** (`#>` lines)\n\n" * join(lines, "\n")
end

function function_hover(s::Server, doc::Document, result, file::JuliaFile, name)
    parts = String[]
    for def in definitions_named(file, name)
        push!(parts, contract_markdown(def, doc))
    end
    doc_text = get(result["docs"], name, nothing)
    doc_text === nothing || push!(parts, doc_text)
    for f in result["functions"]
        f["julia"] == name || continue
        header = "**VJL** `$(f["signature"])` → proof name `$(f["name"])`" * (f["contract"] ? ", verified with its contract" : ", checked in its callers")
        isempty(f["loops"]) || (header *= "; loops " * join(("`$(l["name"])` (line $(l["line"]))" for l in f["loops"]), ", "))
        push!(parts, header)
        isempty(f["lean"]) || push!(parts, "Generated Lean:\n\n" * lean_block(f["lean"]))
    end
    for sp in result["specs"]
        sp["name"] == name || continue
        push!(parts, "**@spec** `$(name)(" * join(("$(p[1])::$(p[2])" for p in sp["params"]), ", ") * ")`: a function for contracts")
        isempty(sp["lean"]) || push!(parts, "Its meaning in Lean:\n\n" * lean_block(sp["lean"]))
    end
    for lib in result["library"]
        endswith(lib["name"], name) || continue
        push!(parts, "**@library** contract, an assumption nothing checks: `$(lib["name"])(" *
                     join(("$(n)::$(t)" for (n, t) in zip(lib["params"], lib["types"])), ", ") * ")::$(lib["result"])`")
    end
    examples = examples_markdown(s, doc, name)
    isempty(examples) || push!(parts, examples)
    return parts
end

function evaluation_results(s::Server, doc::Document)
    cached = Base.@lock s.lock get(s.evaluations, doc.uri, nothing)
    cached === nothing && return Dict{String,Any}()
    _, directives, items = cached
    return Dict{String,Any}(d.expression => item for (d, item) in zip(directives, items))
end

function directive_hover(s::Server, doc::Document, line::Int)
    results = evaluation_results(s, doc)
    for d in syntax_of(s, doc).directives
        d.line == line && haskey(results, d.expression) && return markdown_report(results[d.expression])
    end
    return nothing
end

function vjl_hover_julia(s::Server, doc::Document, pos)
    line, character = pos["line"], pos["character"]
    file = syntax_of(s, doc)
    parts = String[]
    directive = directive_hover(s, doc, line)
    directive === nothing || push!(parts, directive)
    w = word_at(doc, line, character)
    w === nothing && return isempty(parts) ? nothing : (join(parts, "\n\n---\n\n"), nothing)
    word = w.text
    range = lsp_range(lsp_position(line, w.first), lsp_position(line, w.last))
    entries = get(s.documentation.entries, word, nothing)
    offset = offset_at(doc, line, character)
    in_contract = any(d -> any(c -> c.first <= offset <= c.last, d.clauses), file.definitions) ||
                  any(d -> d.kind == "spec" && d.first <= offset <= d.last, file.definitions)
    if entries !== nothing && (startswith(word, "@") || in_contract || word in ("bit", "lsb_bits", "slice", "VjlReal", "closedinterval"))
        push!(parts, doc_markdown(entries))
    end
    result = analysis_for(s, doc; wait = analysis_state(s, doc.uri).result === nothing)
    if result !== nothing
        append!(parts, function_hover(s, doc, result, file, word))
        methods, def = enclosing_methods(result, file, doc, offset)
        typed = String[]
        for m in methods
            for slot in m["slots"]
                slot["name"] == word && push!(typed, "`$(word)::$(slot["type"])` in `$(m["signature"])`")
            end
            for c in m["calls"]
                c["line"] == line + 1 && c["name"] == word || continue
                text = "`$(word)(" * join(("::" * a for a in c["arguments"]), ", ") * ")::$(c["type"])`"
                haskey(c, "target") && (text *= " calls `$(c["target"]["method"])` at $(basename(c["target"]["file"])):$(c["target"]["line"])")
                push!(typed, text)
            end
        end
        unique!(typed)
        isempty(typed) || push!(parts, "**Inferred types** (Julia `code_typed`)\n\n" * join(("* " * t for t in typed), "\n"))
    end
    isempty(parts) && return nothing
    return join(parts, "\n\n---\n\n"), range
end

const MACRO_SNIPPETS = [
    ("@requires", "@requires \${1:condition}", "Precondition"),
    ("@ensures", "@ensures \${1:result == }", "Postcondition"),
    ("@modifies", "@modifies \${1:x}", "Arguments the function may change"),
    ("@invariant", "@invariant \${1:1 <= i <= n + 1}", "Loop invariant"),
    ("@decreases", "@decreases \${1:n - i}", "Termination measure"),
    ("@spec", "@spec function \${1:name}(\${2:x}::\${3:Int64})\n    \${0:x}\nend", "A function for contracts"),
    ("@library", "@library function \${1:f}(\${2:x}::\${3:T})::\${4:R}\n    @ensures \${0:true}\nend", "A contract for a function VJL does not compile"),
    ("@model", "@model \${1:LibraryType} \${2:Vector{BigInt}}", "Read a library type as a contract type"),
    ("@instance", "@instance \${1:f}(::\${2:UInt64})", "A concrete signature to verify"),
    ("@impure", "@impure", "A library function that reads outside state")]

const TEMPLATE_SNIPPETS = [
    ("contract", "@requires \${1:true}\n@ensures \${2:result == }", "@requires and @ensures"),
    ("loop invariant", "@invariant \${1:1 <= i <= n + 1}\n@decreases \${2:n + 1 - i}", "@invariant and @decreases at the top of a loop body"),
    ("all", "all(\${1:k} -> \${2:v[k] >= 0}, \${3:1:length(v)})", "Every element of a range satisfies P"),
    ("any", "any(\${1:k} -> \${2:v[k] == x}, \${3:1:length(v)})", "Some element of a range satisfies P"),
    ("count", "count(\${1:k} -> \${2:P}, \${3:1:length(v)})", "How many elements satisfy P"),
    ("sum", "sum(\${1:v[k]} for \${2:k} in \${3:1:length(v)})", "A sum over a range"),
    ("old", "old(\${1:x})", "The entry value of a parameter or global"),
    ("result", "result", "The returned value"),
    ("bit", "bit(\${1:x}, \${2:j})", "Bit j of x (using VJL.Spec)"),
    ("lsb_bits", "lsb_bits(\${1:bytes}, \${2:p}, \${3:n})", "n bits of a byte vector (using VJL.Spec)"),
    ("slice", "slice(\${1:v}, \${2:a}, \${3:b})", "The part of v[a:b] inside v (using VJL.Spec)"),
    ("VjlReal", "VjlReal(\${1:x})", "The exact real value"),
    ("closedinterval", "closedinterval(\${1:lo}, \${2:hi})", "A real interval for all and any"),
    ("#> evaluate", "#> \${1:expression}", "Evaluate with Julia and with the contract meaning")]

function snippet_item(label, snippet, detail, docs; kind = 15)
    item = Dict{String,Any}("label" => label, "kind" => kind, "detail" => detail, "insertText" => snippet,
                            "insertTextFormat" => 2, "data" => Dict("vjl-origin" => "vjl"), "sortText" => "0" * label)
    entries = get(docs.entries, label, nothing)
    entries === nothing || (item["documentation"] = Dict("kind" => "markdown", "value" => doc_markdown(entries)))
    return item
end

function vjl_completion_julia(s::Server, doc::Document, pos)
    items = Any[]
    text = line_text(doc, pos["line"])
    before = text[1:prevind(text, utf16_to_byte(text, pos["character"]))]
    for (label, snippet, detail) in MACRO_SNIPPETS
        item = snippet_item(label, snippet, detail, s.documentation; kind = 14)
        if endswith(before, "@")
            item["insertText"] = snippet[2:end]
            item["filterText"] = label[2:end]
        end
        push!(items, item)
    end
    endswith(before, "@") && return items
    for (label, snippet, detail) in TEMPLATE_SNIPPETS
        push!(items, snippet_item(label, snippet, detail, s.documentation))
    end
    result = analysis_for(s, doc; wait = false)
    if result !== nothing
        for sp in result["specs"]
            args = join(("\${$(k):$(p[1])}" for (k, p) in enumerate(sp["params"])), ", ")
            push!(items, Dict{String,Any}("label" => sp["name"], "kind" => 3, "insertTextFormat" => 2,
                                          "insertText" => "$(sp["name"])($args)", "data" => Dict("vjl-origin" => "vjl"),
                                          "detail" => "@spec $(sp["name"])(" * join(("$(p[1])::$(p[2])" for p in sp["params"]), ", ") * ")",
                                          "documentation" => Dict("kind" => "markdown", "value" => "```julia\n$(sp["body"])\n```\n\n" * lean_block(sp["lean"]))))
        end
    end
    return items
end

evaluation_prompt(doc::Document, def::Definition) =
    Dict{String,Any}("uri" => doc.uri, "name" => def.name, "signature" => def.signature,
                     "line" => position_at(doc, def.name_first)["line"], "prompt" => true,
                     "clauses" => [c.expression for c in def.clauses if c.kind in ("requires", "ensures")])

function contract_sources!(item, file::JuliaFile)
    m = match(r"^\s*([A-Za-z_][\w!]*)\s*\(", item["expression"])
    m === nothing && return item
    k = findfirst(d -> d.name == m[1] && any(c -> c.kind in ("requires", "ensures"), d.clauses), file.definitions)
    k === nothing && return item
    def = file.definitions[k]
    for row in item["rows"]
        h = match(r"^(requires|ensures) (\d+)$", row["label"])
        h === nothing && continue
        clauses = [c for c in def.clauses if c.kind == h[1]]
        n = parse(Int, h[2])
        n <= length(clauses) && (row["source"] = clauses[n].expression)
    end
    return item
end

function code_lenses_julia(s::Server, doc::Document)
    file = syntax_of(s, doc)
    refreshing = capability(s.client_capabilities, "workspace", "codeLens", "refreshSupport") == true
    result = analysis_for(s, doc; wait = !refreshing && analysis_state(s, doc.uri).result === nothing)
    lenses = Any[]
    lens(def, title, command, args) = push!(lenses, Dict{String,Any}(
        "range" => range_of(doc, def.name_first, def.name_last),
        "command" => Dict{String,Any}("title" => title, "command" => command, "arguments" => [args])))
    for def in file.definitions
        if def.kind == "spec"
            lens(def, "▶ Evaluate $(def.name)(…)", "vjl.evaluate", evaluation_prompt(doc, def))
        elseif any(c -> c.kind in ("requires", "ensures"), def.clauses)
            f = result === nothing ? nothing : findfirst(x -> x["julia"] == def.name && x["contract"], result["functions"])
            stage = analysis_state(s, doc.uri).stage
            status = result === nothing ? (isempty(stage) ? "VJL: analysing" : "VJL: analysing, $stage") :
                     f === nothing || !result["compiled"] ? "VJL: not translated, see the diagnostics" :
                     "VJL: translated as " * result["functions"][f]["name"]
            push!(lenses, Dict{String,Any}("range" => range_of(doc, def.name_first, def.name_last),
                                           "command" => Dict{String,Any}("title" => status, "command" => "")))
            lens(def, "Generated Lean", "vjl.showGenerated", Dict("uri" => doc.uri))
            task = analysis_state(s, doc.uri).task
            isempty(task) ? lens(def, "Verify", "vjl.verify", Dict("uri" => doc.uri)) :
                push!(lenses, Dict{String,Any}("range" => range_of(doc, def.name_first, def.name_last),
                                               "command" => Dict{String,Any}("title" => "VJL: verifying, $task", "command" => "")))
            f === nothing || lens(def, "▶ Check contract on $(def.name)(…)", "vjl.evaluate", evaluation_prompt(doc, def))
        end
    end
    return lenses
end

function inlay_hints_julia(s::Server, doc::Document, range)
    hints = Any[]
    first_line = range["start"]["line"]
    last_line = range["end"]["line"]
    result = analysis_for(s, doc; wait = false)
    st = analysis_state(s, doc.uri)
    methods = result !== nothing ? result["methods"] :
              st.partial !== nothing && st.partial[1] == doc.version ? get(st.partial[2], "methods", Any[]) : Any[]
    if option(s, "typeHints", true) != false
        seen = Set{Tuple{String,String}}()
        for m in methods
            m["file"] == doc.path || continue
            for a in m["assignments"]
                line = a["line"] - 1
                first_line <= line <= last_line || continue
                key = (m["signature"], a["name"])
                key in seen && continue
                push!(seen, key)
                text = line_text(doc, line)
                hit = match(Regex("(?<![\\w.])" * escape_string(a["name"]) * "(?=\\s*(?:[-+*/^&|%]|<<|>>|÷)?=(?!=))"), text)
                hit === nothing && continue
                stop = hit.offset + ncodeunits(hit.match)
                push!(hints, Dict{String,Any}("position" => lsp_position(line, byte_to_utf16(text, stop)),
                                              "label" => "::" * a["type"], "kind" => 1, "paddingLeft" => false))
            end
        end
    end
    results = evaluation_results(s, doc)
    if !isempty(results)
        for d in syntax_of(s, doc).directives
            item = get(results, d.expression, nothing)
            item === nothing && continue
            first_line <= d.line <= last_line || continue
            text = line_text(doc, d.line)
            push!(hints, Dict{String,Any}("position" => lsp_position(d.line, utf16_length(text)), "label" => inlay_label(item),
                                          "paddingLeft" => true, "tooltip" => Dict("kind" => "markdown", "value" => markdown_report(item))))
        end
    end
    return hints
end

function loop_needs_invariant(doc::Document, line::Int)
    text = line_text(doc, line)
    match(r"^\s*(while|for)\b", text) === nothing && return nothing
    indent = match(r"^\s*", text).match
    for k in line+1:line_count(doc)-1
        next = line_text(doc, k)
        isempty(strip(next)) && continue
        startswith(lstrip(next), "@invariant") && return nothing
        body = match(r"^\s*", next).match
        return length(body) > length(indent) ? body : indent * "    "
    end
    return indent * "    "
end

function code_actions_julia(s::Server, doc::Document, params)
    actions = Any[]
    r = params["range"]
    a = offset_at(doc, r["start"]["line"], r["start"]["character"])
    b = offset_at(doc, r["end"]["line"], r["end"]["character"])
    if b > a
        selected = strip(String(codeunits(doc.text)[a:b-1]))
        selected = replace(selected, r"^#>\s*" => "")
        if !isempty(selected) && !occursin('\n', selected)
            push!(actions, Dict{String,Any}("title" => "VJL: evaluate `$selected` with Julia and with the contract meaning", "kind" => "refactor",
                                            "command" => Dict("title" => "Evaluate", "command" => "vjl.evaluate",
                                                              "arguments" => [Dict("uri" => doc.uri, "expression" => selected,
                                                                                   "line" => r["start"]["line"])])))
        end
    end
    line = r["start"]["line"]
    body = loop_needs_invariant(doc, line)
    if body !== nothing
        insert = lsp_position(line + 1, 0)
        push!(actions, Dict{String,Any}("title" => "VJL: add a loop invariant and measure", "kind" => "quickfix",
            "edit" => Dict("changes" => Dict(doc.uri => [Dict("range" => lsp_range(insert, insert),
                                                               "newText" => "$(body)@invariant true\n$(body)@decreases 0\n")]))))
    end
    file = syntax_of(s, doc)
    offset = offset_at(doc, line, r["start"]["character"])
    def = definition_at(file, offset)
    if def !== nothing && def.kind == "function"
        if any(c -> c.kind in ("requires", "ensures"), def.clauses)
            push!(actions, Dict{String,Any}("title" => "VJL: show the generated Lean", "kind" => "source",
                                            "command" => Dict("title" => "Generated Lean", "command" => "vjl.showGenerated", "arguments" => [Dict("uri" => doc.uri)])))
            push!(actions, Dict{String,Any}("title" => "VJL: verify this file", "kind" => "source",
                                            "command" => Dict("title" => "Verify", "command" => "vjl.verify", "arguments" => [Dict("uri" => doc.uri)])))
        elseif position_at(doc, def.first)["line"] == line
            sig_line = position_at(doc, def.name_first)["line"]
            head = line_text(doc, sig_line)
            if startswith(lstrip(head), "function")
                indent = match(r"^\s*", head).match * "    "
                insert = lsp_position(sig_line + 1, 0)
                push!(actions, Dict{String,Any}("title" => "VJL: add a contract", "kind" => "refactor",
                    "edit" => Dict("changes" => Dict(doc.uri => [Dict("range" => lsp_range(insert, insert),
                                                                       "newText" => "$(indent)@requires true\n$(indent)@ensures true\n")]))))
            end
        end
    end
    return actions
end

function definitions_julia(s::Server, doc::Document, pos)
    w = word_at(doc, pos["line"], pos["character"])
    w === nothing && return Any[]
    file = syntax_of(s, doc)
    out = Any[]
    offset = offset_at(doc, pos["line"], pos["character"])
    in_contract = any(d -> any(c -> c.first <= offset <= c.last, d.clauses), file.definitions)
    if in_contract
        for def in definitions_named(file, w.text)
            push!(out, Dict{String,Any}("uri" => doc.uri, "range" => range_of(doc, def.name_first, def.name_last)))
        end
    end
    if s.julia === nothing
        result = analysis_for(s, doc; wait = false)
        if result !== nothing
            methods, _ = enclosing_methods(result, file, doc, offset)
            for m in methods, c in m["calls"]
                c["line"] == pos["line"] + 1 && c["name"] == w.text && haskey(c, "target") && isabspath(c["target"]["file"]) || continue
                at = lsp_position(c["target"]["line"] - 1, 0)
                push!(out, Dict{String,Any}("uri" => path_uri(c["target"]["file"]), "range" => lsp_range(at, at)))
            end
        end
    end
    return unique(out)
end
