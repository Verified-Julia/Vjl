# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Goal
    name::String
    older::String
    kind::String
    label::String
    line::Int
    text::String
end

const GEN_IMPORT = r"^import\s+Gen\.([\p{L}_][\p{L}\p{N}_']*)"m

function proof_source(s::Server, doc::Document)
    packaged = package_proof_source(doc.path)
    packaged === nothing || return packaged
    m = match(GEN_IMPORT, doc.text)
    name = m === nothing ? splitext(basename(doc.path))[1] : String(m[1])
    examples = joinpath(ROOT, "examples")
    candidates = [joinpath(dirname(doc.path), name * ".jl");
                  [joinpath(examples, group, name * ".jl") for group in readdir(examples)]]
    for uri in keys(s.docs)
        endswith(uri, "/" * name * ".jl") && push!(candidates, uri_path(uri))
    end
    k = findfirst(isfile, candidates)
    return k === nothing ? nothing : candidates[k]
end

function source_analysis(s::Server, doc::Document; wait = true)
    src = proof_source(s, doc)
    src === nothing && return nothing, nothing
    source = source_document(s, src)
    source === nothing && return nothing, nothing
    st = analysis_state(s, source.uri)
    if !wait && st.result !== nothing && st.version != source.version
        @async try
            analysis_for(s, source)
        catch
        end
        return st.result, src
    end
    return analysis_for(s, source; wait = wait || st.result === nothing), src
end

function prepare_proof(s::Server, doc::Document)
    dir = package_proof_directory(doc.path)
    dir === nothing || return prepare_package_proof(s, dir, doc)
    src = proof_source(s, doc)
    src === nothing && return
    match(GEN_IMPORT, doc.text) === nothing && return
    call_worker(s.worker, "generate", Dict{String,Any}("path" => src); timeout = option(s, "generateTimeout", 300))
end

function lean_reopen(s::Server, doc::Document)
    s.lean === nothing && return
    notify(s.lean, "textDocument/didClose", Dict("textDocument" => Dict("uri" => doc.uri)))
    notify(s.lean, "textDocument/didOpen", Dict("textDocument" => Dict("uri" => doc.uri, "languageId" => doc.language,
                                                                        "version" => doc.version, "text" => doc.text)))
end

function prepare_package_proof(s::Server, dir::String, doc::Document)
    code, out, err = run_vjl(["prepare", "--package", dir, doc.path])
    code == 0 || log_message(s, "vjl-lsp: building the modules $(doc.path) imports:\n" * strip(out * err); type = 3)
end

function package_proofs(s::Server, dir::String)
    return [d for d in values(s.docs) if language_of(d.uri) === :lean && package_proof_directory(d.path) == dir]
end

function generated_state()
    gen = joinpath(VJL.ROOT, ".lake", "gen")
    isdir(gen) || return Dict{String,Float64}()
    return Dict(joinpath(r, f) => mtime(joinpath(r, f)) for (r, _, fs) in walkdir(gen) for f in fs)
end

function reprepare_package(s::Server, dir::String, saved::Union{Nothing,Document} = nothing)
    docs = [d for d in package_proofs(s, dir) if d !== saved]
    before = generated_state()
    foreach(d -> prepare_package_proof(s, dir, d), docs)
    saved === nothing && generated_state() == before && return
    foreach(d -> lean_reopen(s, d), docs)
end

function regenerate_for_source(s::Server, source::Document)
    dir = package_directory(source.path)
    dir === nothing || return reprepare_package(s, dir)
    dependents = [d for d in values(s.docs) if language_of(d.uri) === :lean && proof_source(s, d) == source.path]
    isempty(dependents) && return
    r = call_worker(s.worker, "generate", Dict{String,Any}("path" => source.path); timeout = option(s, "generateTimeout", 300))
    r["changed"] || return
    for d in dependents
        lean_reopen(s, d)
    end
end

function verify_tactics(doc::Document)
    found = Tuple{Int,Int,Int}[]
    n = line_count(doc)
    for k in 0:n-1
        text = line_text(doc, k)
        m = match(r"^(\s*)(?:.*:= by\s+)?vjl_verify\b", text)
        m === nothing && continue
        occursin(r"^\s*--", text) && continue
        indent = length(m[1])
        last_line = k
        for j in k+1:n-1
            t = line_text(doc, j)
            isempty(strip(t)) && break
            body = length(t) - length(lstrip(t))
            body > indent && !startswith(lstrip(t), "case") && !startswith(lstrip(t), "·") || break
            last_line = j
        end
        push!(found, (k, last_line, indent))
    end
    return found
end

function parse_goal(text::AbstractString)
    head = first(split(text, '\n'))
    names = [strip(m[1], ['«', '»']) for m in eachmatch(r"(«[^»]*»|[^\s.«»]+)", replace(head, r"^case\s+" => ""))]
    startswith(head, "case ") || (names = String[])
    obl = match(r"Obl\s+Kind\.(\w+)\s+\"([^\"]*)\"", text)
    kind = obl === nothing ? "" : obl[1]
    label = obl === nothing ? "" : obl[2]
    line = 0
    l = match(r"@L(\d+)", label)
    l === nothing || (line = parse(Int, l[1]))
    name = isempty(names) ? replace(label, r"@L.*$" => "") : String(names[1])
    older = length(names) >= 2 ? String(names[2]) : ""
    return Goal(name, older, kind, label, line, text)
end

function case_names(doc::Document)
    names = Set{String}()
    for m in eachmatch(r"^\s*(?:·\s*)?case'?\s+(«[^»]*»|[^\s=|«]+)"m, doc.text)
        push!(names, strip(m[1], ['«', '»']))
    end
    return names
end

function refresh_goals(s::Server, doc::Document)
    s.lean === nothing && return nothing
    version = doc.version
    blocks = verify_tactics(doc)
    goals = Goal[]
    anchors = Tuple{Int,Int,Int}[]
    for (k, last_line, indent) in blocks
        text = line_text(doc, last_line)
        r = request(s.lean, "\$/lean/plainGoal", Dict("textDocument" => Dict("uri" => doc.uri),
                                                       "position" => lsp_position(last_line, utf16_length(text)));
                    timeout = option(s, "goalTimeout", 600))
        result = downstream_result(r)
        result isa AbstractDict || continue
        for g in something(get(result, "goals", nothing), [])
            goal = parse_goal(g)
            isempty(goal.name) || push!(goals, goal)
        end
        push!(anchors, (k, last_line, indent))
    end
    doc.version == version || return nothing
    entry = Dict{String,Any}("version" => version, "goals" => goals, "anchors" => anchors)
    Base.@lock s.lock s.goals[doc.uri] = entry
    publish_goal_diagnostics(s, doc, entry)
    capability(s.client_capabilities, "workspace", "codeLens", "refreshSupport") == true &&
        @async client_request(s, "workspace/codeLens/refresh", nothing; timeout = 10)
    return entry
end

function open_goals(doc::Document, goals)
    cases = case_names(doc)
    return [g for g in goals if !(g.name in cases) && !(g.older in cases)]
end

function publish_goal_diagnostics(s::Server, doc::Document, entry)
    list = Any[]
    goals = entry["goals"]
    if !isempty(goals) && !isempty(entry["anchors"])
        k, _, _ = entry["anchors"][1]
        missing_case = open_goals(doc, goals)
        names = join(("«$(g.name)»" for g in goals[1:min(end, 12)]), ", ") * (length(goals) > 12 ? ", …" : "")
        message = "VJL: $(length(goals)) goal$(length(goals) == 1 ? "" : "s") remain after vjl_verify" *
                  (isempty(missing_case) ? "" : ", $(length(missing_case)) without a case") * ": " * names
        push!(list, Dict{String,Any}("range" => line_range(doc, k), "severity" => 3, "source" => "vjl", "message" => message))
    end
    set_diagnostics!(s, doc.uri, "vjl", list)
end

function lean_progress(s::Server, params)
    uri = capability(params, "textDocument", "uri")
    uri === nothing && return
    processing = get(params, "processing", nothing)
    processing isa AbstractVector && isempty(processing) || return
    doc = get(s.docs, uri, nothing)
    doc === nothing && return
    occursin("vjl_verify", doc.text) || return
    running = Base.@lock s.lock get(s.goal_tasks, uri, nothing)
    running !== nothing && !istaskdone(running) && return
    task = @async try
        refresh_goals(s, doc)
    catch e
        log_message(s, "vjl-lsp: reading goals of $(doc.path): " * sprint(showerror, e); type = 2)
    end
    Base.@lock s.lock s.goal_tasks[uri] = task
end

function current_goals(s::Server, doc::Document; refresh = false)
    entry = Base.@lock s.lock get(s.goals, doc.uri, nothing)
    (refresh || entry === nothing || entry["version"] != doc.version) && (entry = something(refresh_goals(s, doc), entry, Some(nothing)))
    return entry
end

function cached_goal(s::Server, doc::Document, name)
    entry = Base.@lock s.lock get(s.goals, doc.uri, nothing)
    entry === nothing && return nothing
    k = findfirst(g -> g.name == name || g.older == name, entry["goals"])
    return k === nothing ? nothing : entry["goals"][k]
end

function split_goal_name(name::AbstractString)
    m = match(r"^(.+?)\.(entry|loop\d+)\.([a-z]+)(.*)$", name)
    m === nothing && return nothing
    return (; func = String(m[1]), segment = String(m[2]), kind = String(m[3]), site = String(lstrip(m[4], '.')))
end

function find_function(result, proof_name)
    result === nothing && return nothing
    k = findfirst(f -> f["name"] == proof_name, result["functions"])
    return k === nothing ? nothing : result["functions"][k]
end

function source_line(path, line)
    (line >= 1 && isfile(path)) || return nothing
    lines = readlines(path)
    return line <= length(lines) ? lines[line] : nothing
end

function clause_line(path, f, kind)
    lines = isfile(path) ? readlines(path) : String[]
    start = f["line"]
    for k in start:length(lines)
        k > start && match(r"^(function|@spec|@library|end\b)", lines[k]) !== nothing && break
        occursin("@" * kind, lines[k]) && return k
    end
    return start
end

function goal_location(s::Server, doc::Document, result, src, name)
    parts = split_goal_name(name)
    parts === nothing && return nothing
    f = find_function(result, parts.func)
    f === nothing && return nothing
    goal = cached_goal(s, doc, name)
    goal !== nothing && goal.line > 0 && return f["file"], goal.line
    if startswith(parts.site, "loop") || parts.kind in ("inv", "measure")
        m = match(r"loop(\d+)", parts.kind in ("inv", "measure") ? parts.site : parts.segment)
        if m !== nothing
            k = parse(Int, m[1])
            k <= length(f["loops"]) && return f["file"], f["loops"][k]["line"]
        end
    end
    parts.kind == "post" && return f["file"], clause_line(f["file"], f, "ensures")
    if parts.kind in ("pre", "variant")
        callee = match(r"^([^\s(.@]+)", parts.site)
        g = callee === nothing ? nothing : find_function(result, callee[1])
        g === nothing || return g["file"], clause_line(g["file"], g, "requires")
    end
    m = match(r"^loop(\d+)$", parts.segment)
    if m !== nothing
        k = parse(Int, m[1])
        k <= length(f["loops"]) && return f["file"], f["loops"][k]["line"]
    end
    return f["file"], f["line"]
end

function lean_word(doc::Document, pos)
    w = word_at(doc, pos["line"], pos["character"]; dots = true, guillemets = true)
    return w
end

function goal_hover(s::Server, doc::Document, result, src, name)
    parts = split_goal_name(name)
    parts === nothing && return nothing
    lines = String[]
    f = find_function(result, parts.func)
    push!(lines, "**VJL goal** `$name`")
    push!(lines, "function `$(parts.func)`" * (f === nothing ? "" : " (`$(f["signature"])`)") *
                 ", segment `$(parts.segment)`" * (isempty(parts.site) ? "" : ", site `$(parts.site)`"))
    meaning = get(s.documentation.kinds, parts.kind, nothing)
    meaning === nothing || push!(lines, "`$(parts.kind)`: " * meaning)
    location = goal_location(s, doc, result, src, name)
    if location !== nothing
        file, line = location
        text = source_line(file, line)
        text === nothing || push!(lines, "From $(basename(file)):$line\n\n```julia\n$(strip(text))\n```")
    end
    goal = cached_goal(s, doc, name)
    goal === nothing || push!(lines, "```lean\n$(goal.text)\n```")
    return join(lines, "\n\n")
end

function loop_hover(result, name)
    m = match(r"^(.+)\.loop(\d+)$", name)
    m === nothing && return nothing
    f = find_function(result, m[1])
    f === nothing && return nothing
    k = parse(Int, m[2])
    k <= length(f["loops"]) || return nothing
    parts = ["**VJL loop** `$name` of `$(f["signature"])`, line $(f["loops"][k]["line"])"]
    text = source_line(f["file"], f["loops"][k]["line"])
    text === nothing || push!(parts, "```julia\n$(strip(text))\n```")
    default = get(result["loops"], name, nothing)
    default === nothing || push!(parts, "The compiler's template:\n\n```lean\n$default\n```")
    return join(parts, "\n\n")
end

function vjl_hover_lean(s::Server, doc::Document, pos)
    w = lean_word(doc, pos)
    w === nothing && return nothing
    word = w.text
    range = lsp_range(lsp_position(pos["line"], w.first), lsp_position(pos["line"], w.last))
    entries = get(s.documentation.entries, word, nothing)
    entries !== nothing && startswith(word, r"#?vjl_") && return doc_markdown(entries), range
    result, src = source_analysis(s, doc; wait = false)
    result === nothing && return nothing
    if split_goal_name(word) !== nothing
        text = goal_hover(s, doc, result, src, word)
        text === nothing || return text, range
    end
    text = loop_hover(result, word)
    text === nothing || return text, range
    f = find_function(result, word)
    if f !== nothing
        source = source_document(s, f["file"])
        parts = ["**VJL function** `$(f["name"])` is `$(f["signature"])` at $(basename(f["file"])):$(f["line"])"]
        isempty(f["requires"]) || push!(parts, "requires: " * join(("`$r`" for r in f["requires"]), ", "))
        isempty(f["ensures"]) || push!(parts, "ensures: " * join(("`$e`" for e in f["ensures"]), ", "))
        isempty(f["lean"]) || push!(parts, lean_block(f["lean"]))
        entry = Base.@lock s.lock get(s.goals, doc.uri, nothing)
        if entry !== nothing
            mine = [g for g in entry["goals"] if startswith(g.name, f["name"] * ".")]
            cases = case_names(doc)
            isempty(mine) || push!(parts, "Goals left by `vjl_verify`:\n\n" *
                join(("* `$(g.name)`" * (g.name in cases || g.older in cases ? " (has a case)" : "") *
                      (g.line > 0 ? ", line $(g.line)" : "") for g in mine), "\n"))
        end
        return join(parts, "\n\n"), range
    end
    m = match(r"^Specs\.([^.]+)", word)
    if m !== nothing
        k = findfirst(sp -> sp["name"] == m[1], result["specs"])
        if k !== nothing
            sp = result["specs"][k]
            return "**@spec** `$(sp["name"])` at $(basename(sp["file"])):$(sp["line"])\n\n```julia\n$(sp["body"])\n```", range
        end
    end
    word == "Claims" && !isempty(result["fragments"]) && return lean_block(result["fragments"]), range
    return nothing
end

function definitions_lean(s::Server, doc::Document, pos)
    w = lean_word(doc, pos)
    w === nothing && return Any[]
    result, src = source_analysis(s, doc; wait = false)
    result === nothing && return Any[]
    word = w.text
    location = nothing
    if split_goal_name(word) !== nothing
        location = goal_location(s, doc, result, src, word)
    else
        m = match(r"^(.+)\.loop(\d+)$", word)
        f = m === nothing ? find_function(result, word) : find_function(result, m[1])
        if f !== nothing
            k = m === nothing ? 0 : parse(Int, m[2])
            location = 1 <= k <= length(f["loops"]) ? (f["file"], f["loops"][k]["line"]) : (f["file"], f["line"])
        else
            sm = match(r"^Specs\.([^.]+)", word)
            if sm !== nothing
                k = findfirst(sp -> sp["name"] == sm[1], result["specs"])
                k === nothing || (location = (result["specs"][k]["file"], result["specs"][k]["line"]))
            end
        end
    end
    location === nothing && return Any[]
    file, line = location
    return [Dict{String,Any}("uri" => path_uri(file), "range" => lsp_range(lsp_position(line - 1, 0), lsp_position(line - 1, 0)))]
end

const LEAN_SNIPPETS = [
    ("vjl_verify", "vjl_verify", "Prove Claims, leaving named goals for case"),
    ("vjl_verify for", "vjl_verify [\${1}] for \${2:f} [\${3}]", "vjl_verify with lemmas for a function"),
    ("vjl_program", "vjl_program", "Assemble the rest from the contracts"),
    ("vjl_loop", "vjl_loop \${1:f}.loop\${2:1}\n  invariant \${3:True}\n  decreasing \${4:n - i}", "Loop invariant and measure"),
    ("vjl_spec", "vjl_spec \${1:f}\n  requires \${2:True}\n  ensures \${3:True}", "A helper's contract"),
    ("vjl_scan_loop", "vjl_scan_loop \${1:f}.loop\${2:1} over \${3:xs} at \${4:i}\n  invariant fun seen => \${5:True}", "An invariant about the processed prefix"),
    ("vjl_model", "vjl_model \${1:f} => \${2:M}", "Show a @spec function as a Lean function"),
    ("theorem verified", "theorem verified : Claims := by\n  vjl_verify", "The final theorem"),
    ("invariant structure", "structure \${1:Inv} (\${2:n i} : Int) : Prop where\n  \${3:bound} : \${4:i ≤ n + 1}", "An invariant as a structure of named facts")]

function vjl_completion_lean(s::Server, doc::Document, pos)
    items = Any[]
    text = line_text(doc, pos["line"])
    before = text[1:prevind(text, utf16_to_byte(text, pos["character"]))]
    seen = Set{String}()
    for (label, snippet, detail) in LEAN_SNIPPETS
        push!(seen, label)
        push!(items, snippet_item(label, snippet, detail, s.documentation))
    end
    for (key, entries) in s.documentation.entries
        startswith(key, r"#?vjl_") && !(key in seen) || continue
        push!(items, snippet_item(key, key, first(entries).signature, s.documentation; kind = 14))
    end
    result, src = source_analysis(s, doc; wait = false)
    if result !== nothing
        for (name, template) in result["loops"]
            occursin(Regex("vjl_loop\\s+" * escape_string(name) * "\\b"), doc.text) && continue
            push!(items, Dict{String,Any}("label" => "vjl_loop $name", "kind" => 15, "insertText" => template,
                                          "detail" => "the compiler's loop template", "data" => Dict("vjl-origin" => "vjl"),
                                          "sortText" => "0vjl_loop $name"))
        end
        for f in result["functions"]
            (f["contract"] || f["user"]) || continue
            snippet = f["contract"] ? "vjl_spec $(f["name"])" : "vjl_spec $(f["name"])\n  requires \${1:True}\n  ensures \${2:True}"
            push!(items, Dict{String,Any}("label" => "vjl_spec $(f["name"])", "kind" => 15, "insertText" => snippet, "insertTextFormat" => 2,
                                          "detail" => f["signature"], "data" => Dict("vjl-origin" => "vjl"), "sortText" => "0vjl_spec $(f["name"])"))
        end
    end
    entry = Base.@lock s.lock get(s.goals, doc.uri, nothing)
    if entry !== nothing
        for g in open_goals(doc, entry["goals"])
            push!(items, Dict{String,Any}("label" => "case «$(g.name)»", "kind" => 15, "insertTextFormat" => 2,
                                          "insertText" => (endswith(rstrip(before), "case") ? "«$(g.name)» =>\n  \${0:sorry}" : "case «$(g.name)» =>\n  \${0:sorry}"),
                                          "detail" => "open goal" * (g.line > 0 ? " from line $(g.line)" : ""), "data" => Dict("vjl-origin" => "vjl"),
                                          "documentation" => Dict("kind" => "markdown", "value" => "```lean\n$(g.text)\n```"),
                                          "sortText" => "0case $(g.name)"))
        end
    end
    return items
end

function theorem_end(doc::Document, anchor)
    k, last_line, indent = anchor
    n = line_count(doc)
    stop = last_line
    for j in last_line+1:n-1
        t = line_text(doc, j)
        isempty(strip(t)) && continue
        body = length(t) - length(lstrip(t))
        body >= indent || break
        stop = j
    end
    return stop
end

function case_edit(doc::Document, entry)
    isempty(entry["anchors"]) && return nothing
    goals = open_goals(doc, entry["goals"])
    isempty(goals) && return nothing
    anchor = entry["anchors"][1]
    stop = theorem_end(doc, anchor)
    pad = " "^anchor[3]
    text = join(("$(pad)case «$(g.name)» =>\n$(pad)  sorry\n" for g in goals))
    at = lsp_position(stop + 1, 0)
    if stop + 1 >= line_count(doc)
        at = lsp_position(stop, utf16_length(line_text(doc, stop)))
        text = "\n" * text
    end
    return Dict("changes" => Dict(doc.uri => [Dict("range" => lsp_range(at, at), "newText" => text)])), length(goals)
end

function program_line(doc::Document)
    for k in 0:line_count(doc)-1
        startswith(line_text(doc, k), "vjl_program") && return k
    end
    return nothing
end

function code_actions_lean(s::Server, doc::Document, params)
    actions = Any[]
    result, src = source_analysis(s, doc; wait = true)
    result === nothing && return actions
    if !occursin("vjl_program", doc.text) && result["proof"] !== nothing
        whole = isempty(strip(doc.text))
        stop = position_at(doc, ncodeunits(doc.text) + 1)
        range = whole ? lsp_range(lsp_position(0, 0), stop) : lsp_range(stop, stop)
        push!(actions, Dict{String,Any}("title" => "VJL: insert the automatic proof of $(basename(src)) (vjl proof)", "kind" => "source",
                                        "edit" => Dict("changes" => Dict(doc.uri => [Dict("range" => range, "newText" => (whole ? "" : "\n") * result["proof"])]))))
    end
    k = program_line(doc)
    if k !== nothing
        at = lsp_position(k, 0)
        for (name, template) in sort!(collect(result["loops"]); by = first)
            occursin(Regex("vjl_(?:scan_)?loop\\s+" * escape_string(name) * "\\b"), doc.text) && continue
            push!(actions, Dict{String,Any}("title" => "VJL: add the vjl_loop template for $name", "kind" => "quickfix",
                                            "edit" => Dict("changes" => Dict(doc.uri => [Dict("range" => lsp_range(at, at), "newText" => template * "\n\n")]))))
        end
        if result["proof"] !== nothing
            for m in eachmatch(r"^vjl_spec (\S+)"m, result["proof"])
                occursin(Regex("vjl_spec\\s+" * escape_string(m[1]) * "\\b"), doc.text) && continue
                f = find_function(result, m[1])
                text = f !== nothing && !f["contract"] ? "vjl_spec $(m[1])\n  requires True\n  ensures True\n\n" : "vjl_spec $(m[1])\n\n"
                push!(actions, Dict{String,Any}("title" => "VJL: add vjl_spec $(m[1])", "kind" => "quickfix",
                                                "edit" => Dict("changes" => Dict(doc.uri => [Dict("range" => lsp_range(at, at), "newText" => text)]))))
            end
        end
    end
    entry = Base.@lock s.lock get(s.goals, doc.uri, nothing)
    if entry !== nothing && entry["version"] == doc.version
        edit = case_edit(doc, entry)
        if edit !== nothing
            push!(actions, Dict{String,Any}("title" => "VJL: add case stubs for $(edit[2]) open goal$(edit[2] == 1 ? "" : "s")", "kind" => "quickfix",
                                            "edit" => edit[1]))
        end
    end
    return actions
end

function code_lenses_lean(s::Server, doc::Document)
    lenses = Any[]
    anchors = verify_tactics(doc)
    isempty(anchors) && return lenses
    k = anchors[1][1]
    range = line_range(doc, k)
    entry = Base.@lock s.lock get(s.goals, doc.uri, nothing)
    title = if entry === nothing || entry["version"] != doc.version
        "VJL: goals after vjl_verify pending"
    else
        n = length(entry["goals"])
        m = length(open_goals(doc, entry["goals"]))
        n == 0 ? "VJL: vjl_verify leaves no goals" : "VJL: $n goal$(n == 1 ? "" : "s") after vjl_verify, $m without a case" * (m > 0 ? " (add stubs)" : "")
    end
    push!(lenses, Dict{String,Any}("range" => range, "command" => Dict("title" => title, "command" => "vjl.insertCases", "arguments" => [Dict("uri" => doc.uri)])))
    push!(lenses, Dict{String,Any}("range" => range, "command" => Dict("title" => "vjl check", "command" => "vjl.check", "arguments" => [Dict("uri" => doc.uri)])))
    push!(lenses, Dict{String,Any}("range" => range, "command" => Dict("title" => "vjl verify", "command" => "vjl.verify", "arguments" => [Dict("uri" => doc.uri)])))
    return lenses
end
