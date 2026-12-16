# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

supports(ep, key) = ep !== nothing && ep.alive && (c = get(ep.capabilities, key, nothing); c !== nothing && c !== false)

function downstream_task(s::Server, msg, key; timeout = nothing)
    uri = msg["params"]["textDocument"]["uri"]
    ep = endpoint_for(s, uri)
    supports(ep, key) || return nothing
    return ep, @async downstream_result(forward_request(s, ep, msg; timeout = something(timeout, option(s, "requestTimeout", 120))))
end

fetch_downstream(t) = t === nothing ? nothing : fetch(t[2])

function markdown_of(contents)
    contents === nothing && return ""
    contents isa AbstractString && return contents
    if contents isa AbstractDict
        haskey(contents, "kind") && return contents["kind"] == "markdown" ? contents["value"] : "```\n$(contents["value"])\n```"
        haskey(contents, "language") && return "```$(contents["language"])\n$(contents["value"])\n```"
        return ""
    end
    contents isa AbstractVector && return join(filter(!isempty, map(markdown_of, contents)), "\n\n")
    return string(contents)
end

function guarded(f, s::Server, what)
    try
        return f()
    catch e
        log_message(s, "vjl-lsp: $what: " * sprint(showerror, e, catch_backtrace()); type = 2)
        return nothing
    end
end

function hover(s::Server, msg)
    params = msg["params"]
    uri = params["textDocument"]["uri"]
    t = downstream_task(s, msg, "hoverProvider"; timeout = option(s, "hoverTimeout", 60))
    doc = get(s.docs, uri, nothing)
    ours = doc === nothing ? nothing : guarded(s, "hover") do
        language_of(uri) === :julia ? vjl_hover_julia(s, doc, params["position"]) :
        language_of(uri) === :lean ? vjl_hover_lean(s, doc, params["position"]) : nothing
    end
    theirs = fetch_downstream(t)
    text = markdown_of(theirs isa AbstractDict ? get(theirs, "contents", nothing) : nothing)
    ours === nothing && return theirs
    combined = isempty(text) ? ours[1] : text * "\n\n---\n\n" * ours[1]
    result = Dict{String,Any}("contents" => Dict("kind" => "markdown", "value" => combined))
    range = theirs isa AbstractDict ? get(theirs, "range", nothing) : nothing
    range = something(range, ours[2], Some(nothing))
    range === nothing || (result["range"] = range)
    return result
end

function tag_origin!(item, origin)
    item isa AbstractDict || return item
    item["data"] = Dict{String,Any}("vjl-origin" => origin, "data" => get(item, "data", nothing))
    return item
end

function completion(s::Server, msg)
    params = msg["params"]
    uri = params["textDocument"]["uri"]
    t = downstream_task(s, msg, "completionProvider"; timeout = option(s, "completionTimeout", 30))
    doc = get(s.docs, uri, nothing)
    ours = doc === nothing ? nothing : guarded(s, "completion") do
        language_of(uri) === :julia ? vjl_completion_julia(s, doc, params["position"]) :
        language_of(uri) === :lean ? vjl_completion_lean(s, doc, params["position"]) : Any[]
    end
    theirs = fetch_downstream(t)
    items = Any[]
    incomplete = false
    if theirs isa AbstractVector
        items = theirs
    elseif theirs isa AbstractDict
        items = something(get(theirs, "items", nothing), Any[])
        incomplete = get(theirs, "isIncomplete", false) == true
    end
    origin = t === nothing ? "" : t[1].name
    foreach(item -> tag_origin!(item, origin), items)
    return Dict{String,Any}("isIncomplete" => incomplete, "items" => vcat(items, something(ours, Any[])))
end

function resolve_item(s::Server, msg, method)
    item = msg["params"]
    data = item isa AbstractDict ? get(item, "data", nothing) : nothing
    data isa AbstractDict && haskey(data, "vjl-origin") || return item
    origin = data["vjl-origin"]
    ep = origin == "julia" ? s.julia : origin == "lean" ? s.lean : nothing
    ep === nothing && return item
    inner = copy(item)
    inner["data"] = data["data"]
    inner["data"] === nothing && delete!(inner, "data")
    resolved = downstream_result(forward_request(s, ep, Dict{String,Any}("id" => msg["id"], "method" => method, "params" => inner); timeout = 30))
    resolved isa AbstractDict || return item
    return tag_origin!(resolved, origin)
end

function locations(x)
    x === nothing && return Any[]
    x isa AbstractDict && return [location_of(x)]
    return [location_of(l) for l in x]
end

location_of(l) = haskey(l, "targetUri") ? Dict{String,Any}("uri" => l["targetUri"], "range" => get(l, "targetSelectionRange", l["targetRange"])) : l

function definition(s::Server, msg)
    params = msg["params"]
    uri = params["textDocument"]["uri"]
    t = downstream_task(s, msg, "definitionProvider"; timeout = 60)
    doc = get(s.docs, uri, nothing)
    ours = doc === nothing ? nothing : guarded(s, "definition") do
        language_of(uri) === :julia ? definitions_julia(s, doc, params["position"]) :
        language_of(uri) === :lean ? definitions_lean(s, doc, params["position"]) : Any[]
    end
    theirs = locations(fetch_downstream(t))
    all = vcat(something(ours, Any[]), theirs)
    return isempty(all) ? nothing : all
end

function code_actions(s::Server, msg)
    params = msg["params"]
    uri = params["textDocument"]["uri"]
    t = downstream_task(s, msg, "codeActionProvider"; timeout = 30)
    doc = get(s.docs, uri, nothing)
    ours = doc === nothing ? nothing : guarded(s, "code actions") do
        language_of(uri) === :julia ? code_actions_julia(s, doc, params) :
        language_of(uri) === :lean ? code_actions_lean(s, doc, params) : Any[]
    end
    theirs = something(fetch_downstream(t), Any[])
    origin = t === nothing ? "" : t[1].name
    for a in theirs
        a isa AbstractDict && haskey(a, "data") && tag_origin!(a, origin)
    end
    return vcat(theirs, something(ours, Any[]))
end

function code_lenses(s::Server, msg)
    uri = msg["params"]["textDocument"]["uri"]
    t = downstream_task(s, msg, "codeLensProvider"; timeout = 30)
    doc = get(s.docs, uri, nothing)
    ours = doc === nothing ? nothing : guarded(s, "code lenses") do
        language_of(uri) === :julia ? code_lenses_julia(s, doc) :
        language_of(uri) === :lean ? code_lenses_lean(s, doc) : Any[]
    end
    return vcat(something(fetch_downstream(t), Any[]), something(ours, Any[]))
end

function inlay_hints(s::Server, msg)
    params = msg["params"]
    uri = params["textDocument"]["uri"]
    t = downstream_task(s, msg, "inlayHintProvider"; timeout = 30)
    doc = get(s.docs, uri, nothing)
    ours = doc === nothing || language_of(uri) !== :julia ? nothing : guarded(s, "inlay hints") do
        inlay_hints_julia(s, doc, params["range"])
    end
    return vcat(something(fetch_downstream(t), Any[]), something(ours, Any[]))
end

function argument_dict(arguments)
    isempty(arguments) && return Dict{String,Any}()
    a = arguments[1]
    a isa AbstractDict && return a
    a isa AbstractString && return Dict{String,Any}("uri" => a, "expression" => get(arguments, 2, nothing))
    return Dict{String,Any}()
end

function document_for(s::Server, uri)
    doc = get(s.docs, uri, nothing)
    doc !== nothing && return doc
    path = uri_path(uri)
    isfile(path) || error("no document $uri")
    return Document(uri, language_of(uri) === :lean ? "lean4" : "julia", 0, read(path, String))
end

const CLI_STAGES = [("Julia lowering", "preparing Lean", 20), ("Lean toolchain", "checking the VJL library", 30),
                    ("source-checked VJL library", "elaborating the contracts", 40), ("trusted Gen.", "elaborating the proof", 50),
                    ("proof imports", "elaborating the proof", 55), ("proof modules", "exporting the proof", 75),
                    ("Proof", "exporting the proof", 75), ("proof export", "replaying the proof in the kernel", 82),
                    ("kernel replay", "reporting", 98)]

function cli_stage(line)
    m = match(r"^vjl timing\s+\S+ s\s+(.*)$", line)
    m === nothing && return nothing
    k = findfirst(st -> startswith(m.captures[1], st[1]), CLI_STAGES)
    return k === nothing ? missing : CLI_STAGES[k]
end

function run_cli(s::Server, args; title, token = nothing, source = nothing)
    vjl = joinpath(ROOT, "bin", "vjl")
    lines = String[]
    cmd = addenv(Cmd(Cmd([vjl; args]); dir = ROOT), "VJL_JULIA" => julia_executable(), "VJL_TIMING" => "1")
    st = source === nothing ? nothing : analysis_state(s, path_uri(source))
    process = with_progress(s, "VJL: $title"; report = true, token) do update
        stage(message, percentage) = (update(message, percentage); st === nothing || (st.task = "$message ($percentage%)"; refresh_lenses(s)))
        stage("translating the contracts", 5)
        pipe = Pipe()
        p = run(pipeline(ignorestatus(cmd); stdout = pipe, stderr = pipe); wait = false)
        close(pipe.in)
        try
            for line in eachline(pipe)
                found = cli_stage(line)
                found === nothing && (push!(lines, line); continue)
                found === missing || stage(found[2], found[3])
            end
            wait(p)
        finally
            st === nothing || (st.task = ""; refresh_lenses(s))
        end
        p
    end
    output = join(lines, "\n")
    code = process.exitcode
    verdict = something(findlast(l -> occursin(r"^(verified|rejected|infrastructure-error|ok|the proof)", l), split(output, '\n')), 0)
    headline = verdict == 0 ? strip(last(split(rstrip(output), '\n'))) : split(output, '\n')[verdict]
    return Dict{String,Any}("exitcode" => code, "output" => output, "headline" => headline, "title" => title,
                            "command" => "vjl " * join(args, " "))
end

function example_line(s::Server, doc::Document, name, line)
    file = syntax_of(s, doc)
    def = nothing
    if name !== nothing
        k = findfirst(d -> d.name == name, file.definitions)
        k === nothing || (def = file.definitions[k])
    elseif line !== nothing
        offset = offset_at(doc, line, 0)
        for d in file.definitions
            d.first <= offset <= d.last || continue
            (def === nothing || d.last - d.first > def.last - def.first) && (def = d)
        end
    end
    after = def !== nothing ? position_at(doc, def.last)["line"] : line !== nothing ? line : line_count(doc) - 1
    next = after + 1
    while next < line_count(doc) && match(DIRECTIVE, line_text(doc, next)) !== nothing
        next += 1
    end
    return after, next
end

function add_example(s::Server, doc::Document, expression, name, line)
    after, next = example_line(s, doc, name, line)
    at = findfirst(k -> (m = match(DIRECTIVE, line_text(doc, k)); m !== nothing && m[1] == expression), after+1:next-1)
    edit = nothing
    if at === nothing || isempty(expression)
        if next < line_count(doc)
            at, insert, text = next, lsp_position(next, 0), "#> $expression\n"
        else
            last_line = line_count(doc) - 1
            at, insert, text = next, lsp_position(last_line, utf16_length(line_text(doc, last_line))), "\n#> $expression"
        end
        edit = Dict("changes" => Dict(doc.uri => [Dict("range" => lsp_range(insert, insert), "newText" => text)]))
        r = client_request(s, "workspace/applyEdit", Dict("label" => "VJL: example", "edit" => edit); timeout = 60)
        result = downstream_result(r)
        result isa AbstractDict && get(result, "applied", false) == true || return Dict{String,Any}("applied" => false, "edit" => edit)
    else
        at = after + at
    end
    open_paren, close_paren = findfirst('(', expression), findlast(')', expression)
    a, b = open_paren !== nothing && close_paren !== nothing && close_paren > open_paren ?
           (open_paren, close_paren - 1) : (0, ncodeunits(expression))
    prefix = "#> "
    selection = lsp_range(lsp_position(at, utf16_length(prefix * expression[1:a])),
                          lsp_position(at, utf16_length(prefix * expression[1:prevind(expression, b + 1)])))
    if capability(s.client_capabilities, "window", "showDocument", "support") == true
        client_request(s, "window/showDocument", Dict("uri" => doc.uri, "takeFocus" => true, "selection" => selection); timeout = 30)
    end
    return Dict{String,Any}("applied" => true, "line" => at, "selection" => selection, "edit" => edit)
end

function source_and_proof(s::Server, uri)
    path = uri_path(uri)
    if language_of(uri) === :lean
        doc = document_for(s, uri)
        src = proof_source(s, doc)
        src === nothing && error("no Julia source for $(basename(path))")
        return src, path
    end
    proof = splitext(path)[1] * ".lean"
    return path, isfile(proof) ? proof : nothing
end

function execute_command(s::Server, command, arguments; token = nothing)
    args = argument_dict(arguments)
    uri = get(args, "uri", nothing)
    if command == "vjl.evaluate"
        doc = document_for(s, uri)
        expression = get(args, "expression", nothing)
        expression === nothing && error("vjl.evaluate needs an expression: a call of $(get(args, "signature", "a function")), for example")
        result = evaluate_expressions(s, doc.path, doc.text, [expression])
        item = contract_sources!(result["items"][1], syntax_of(s, doc))
        item["markdown"] = markdown_report(item)
        item["table"] = evaluation_table(item)
        item["text"] = plain_report(item)
        return item
    elseif command == "vjl.addExample"
        doc = document_for(s, uri)
        return add_example(s, doc, strip(get(args, "expression", "")), get(args, "name", nothing), get(args, "line", nothing))
    elseif command == "vjl.showGenerated"
        src, _ = source_and_proof(s, uri)
        r = call_worker(s.worker, "generate", Dict{String,Any}("path" => src); timeout = option(s, "generateTimeout", 300))
        target = path_uri(r["path"])
        if capability(s.client_capabilities, "window", "showDocument", "support") == true
            client_request(s, "window/showDocument", Dict("uri" => target, "takeFocus" => true); timeout = 30)
        else
            show_message(s, "VJL: the generated module is $(r["path"])")
        end
        return Dict{String,Any}("uri" => target, "path" => r["path"])
    elseif command == "vjl.verify"
        src, proof = source_and_proof(s, uri)
        return run_cli(s, proof === nothing ? ["verify", src] : ["verify", src, proof]; title = "verify $(basename(src))", token, source = src)
    elseif command == "vjl.check"
        src, proof = source_and_proof(s, uri)
        return run_cli(s, proof === nothing ? ["check", src] : ["check", src, proof]; title = "check $(basename(src))", token, source = src)
    elseif command == "vjl.goals"
        doc = document_for(s, uri)
        entry = current_goals(s, doc; refresh = get(args, "refresh", false) == true)
        entry === nothing && return Any[]
        cases = case_names(doc)
        return [Dict{String,Any}("name" => g.name, "older" => g.older, "kind" => g.kind, "line" => g.line, "text" => g.text,
                                 "case" => g.name in cases || g.older in cases) for g in entry["goals"]]
    elseif command == "vjl.insertCases"
        doc = document_for(s, uri)
        entry = current_goals(s, doc)
        entry === nothing && return Dict{String,Any}("applied" => false, "count" => 0)
        edit = case_edit(doc, entry)
        edit === nothing && return Dict{String,Any}("applied" => false, "count" => 0, "message" => "every goal has a case")
        r = client_request(s, "workspace/applyEdit", Dict("label" => "VJL: case stubs", "edit" => edit[1]); timeout = 60)
        return Dict{String,Any}("applied" => downstream_result(r) isa AbstractDict && get(downstream_result(r), "applied", false) == true,
                                "count" => edit[2], "edit" => edit[1])
    elseif command == "vjl.insertSkeleton"
        doc = document_for(s, uri)
        actions = code_actions_lean(s, doc, Dict("range" => lsp_range(lsp_position(0, 0), lsp_position(0, 0))))
        k = findfirst(a -> startswith(a["title"], "VJL: insert the automatic proof"), actions)
        k === nothing && return Dict{String,Any}("applied" => false)
        r = client_request(s, "workspace/applyEdit", Dict("label" => "VJL: automatic proof", "edit" => actions[k]["edit"]); timeout = 60)
        return Dict{String,Any}("applied" => true, "edit" => actions[k]["edit"])
    elseif command == "vjl.analysis"
        doc = document_for(s, uri)
        result = language_of(uri) === :lean ? first(source_analysis(s, doc)) : analysis_for(s, doc)
        result === nothing && error("no analysis for $uri")
        summary = "VJL: $(result["module"]): " * (result["compiled"] ? "compiles" : "does not compile") * "; " *
                  join(("$(f["signature"]) as $(f["name"])" for f in result["functions"] if f["contract"]), ", ")
        return Dict{String,Any}("module" => result["module"], "compiled" => result["compiled"], "diagnostics" => result["diagnostics"],
                                "functions" => [f["name"] for f in result["functions"]], "specs" => [sp["name"] for sp in result["specs"]],
                                "summary" => summary)
    end
    error("unknown command $command")
end
