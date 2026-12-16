# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const VERSION_STRING = "0.1.0"

const VJL_COMMANDS = ["vjl.evaluate", "vjl.addExample", "vjl.showGenerated", "vjl.verify", "vjl.check", "vjl.insertCases",
                      "vjl.insertSkeleton", "vjl.goals", "vjl.analysis"]

mutable struct AnalysisState
    version::Int
    result::Union{Nothing,Dict{String,Any}}
    lock::ReentrantLock
    stage::String
    partial::Union{Nothing,Tuple{Int,Dict{String,Any}}}
    task::String
end

mutable struct Server
    out::IO
    out_lock::ReentrantLock
    docs::Dict{String,Document}
    julia::Union{Nothing,Endpoint}
    lean::Union{Nothing,Endpoint}
    worker::WorkerClient
    documentation::Documentation
    client_capabilities::Dict{String,Any}
    options::Dict{String,Any}
    forwarded::Dict{String,Tuple{Endpoint,Any}}
    client_requests::Dict{Any,Tuple{Endpoint,Int}}
    next_id::Int
    lock::ReentrantLock
    diagnostics::Dict{String,Dict{String,Any}}
    analyses::Dict{String,AnalysisState}
    syntax::Dict{String,Tuple{Int,JuliaFile}}
    evaluations::Dict{String,Any}
    goals::Dict{String,Any}
    goal_tasks::Dict{String,Task}
    responses::Dict{String,Channel{Any}}
    lean_open::Set{String}
    shutdown::Bool
    exited::Bool
end

function Server(out::IO; worker = WorkerClient(default_worker_command()))
    return Server(out, ReentrantLock(), Dict{String,Document}(), nothing, nothing, worker,
                  load_documentation(joinpath(ROOT, "README.md")), Dict{String,Any}(), Dict{String,Any}(),
                  Dict{String,Tuple{Endpoint,Any}}(), Dict{Any,Tuple{Endpoint,Int}}(), 0, ReentrantLock(),
                  Dict{String,Dict{String,Any}}(), Dict{String,AnalysisState}(), Dict{String,Tuple{Int,JuliaFile}}(),
                  Dict{String,Any}(), Dict{String,Any}(), Dict{String,Task}(), Dict{String,Channel{Any}}(), Set{String}(), false, false)
end

send_client(s::Server, msg) = write_message(s.out, s.out_lock, msg)

respond(s::Server, id, result) = send_client(s, Dict{String,Any}("jsonrpc" => "2.0", "id" => id, "result" => result))

respond_error(s::Server, id, code, message) =
    send_client(s, Dict{String,Any}("jsonrpc" => "2.0", "id" => id, "error" => Dict("code" => code, "message" => message)))

notify_client(s::Server, method, params) = send_client(s, Dict{String,Any}("jsonrpc" => "2.0", "method" => method, "params" => params))

function client_request(s::Server, method, params; timeout = 60)
    id = Base.@lock s.lock "vjl-$(s.next_id += 1)"
    ch = Channel{Any}(4)
    Base.@lock s.lock s.responses[id] = ch
    send_client(s, Dict{String,Any}("jsonrpc" => "2.0", "id" => id, "method" => method, "params" => params))
    return await_response(ch, timeout)
end

log_message(s::Server, text; type = 4) = notify_client(s, "window/logMessage", Dict("type" => type, "message" => text))
show_message(s::Server, text; type = 3) = notify_client(s, "window/showMessage", Dict("type" => type, "message" => text))

function with_progress(f, s::Server, title; report = false, token = nothing)
    if token === nothing && capability(s.client_capabilities, "window", "workDoneProgress") != true
        return report ? f((message, percentage) -> nothing) : f()
    end
    started = token !== nothing
    if token === nothing
        token = Base.@lock s.lock "vjl-progress-$(s.next_id += 1)"
        created = client_request(s, "window/workDoneProgress/create", Dict("token" => token); timeout = 10)
        started = created isa AbstractDict && !haskey(created, "error")
    end
    started && notify_client(s, "\$/progress", Dict("token" => token, "value" =>
        Dict{String,Any}("kind" => "begin", "title" => title, "percentage" => 0)))
    update(message, percentage) = started && notify_client(s, "\$/progress", Dict("token" => token, "value" =>
        Dict{String,Any}("kind" => "report", "message" => message, "percentage" => percentage)))
    try
        return report ? f(update) : f()
    finally
        started && notify_client(s, "\$/progress", Dict("token" => token, "value" => Dict("kind" => "end")))
    end
end

language_of(uri::AbstractString) = endswith(uri, ".jl") ? :julia : endswith(uri, ".lean") ? :lean : :other

endpoint_for(s::Server, uri) = (l = language_of(uri); l === :julia ? s.julia : l === :lean ? s.lean : nothing)

function capability(c, keys...)
    for k in keys
        c isa AbstractDict || return nothing
        c = get(c, k, nothing)
    end
    return c
end

const PROVIDERS = Dict(
    "textDocument/documentColor" => "colorProvider",
    "textDocument/colorPresentation" => "colorProvider",
    "textDocument/documentHighlight" => "documentHighlightProvider",
    "textDocument/documentSymbol" => "documentSymbolProvider",
    "textDocument/references" => "referencesProvider",
    "textDocument/rename" => "renameProvider",
    "textDocument/prepareRename" => "renameProvider",
    "textDocument/formatting" => "documentFormattingProvider",
    "textDocument/rangeFormatting" => "documentRangeFormattingProvider",
    "textDocument/rangesFormatting" => "documentRangeFormattingProvider",
    "textDocument/onTypeFormatting" => "documentOnTypeFormattingProvider",
    "textDocument/signatureHelp" => "signatureHelpProvider",
    "textDocument/declaration" => "declarationProvider",
    "textDocument/typeDefinition" => "typeDefinitionProvider",
    "textDocument/implementation" => "implementationProvider",
    "textDocument/foldingRange" => "foldingRangeProvider",
    "textDocument/selectionRange" => "selectionRangeProvider",
    "textDocument/semanticTokens/full" => "semanticTokensProvider",
    "textDocument/semanticTokens/full/delta" => "semanticTokensProvider",
    "textDocument/semanticTokens/range" => "semanticTokensProvider",
    "textDocument/documentLink" => "documentLinkProvider",
    "textDocument/linkedEditingRange" => "linkedEditingRangeProvider",
    "textDocument/prepareCallHierarchy" => "callHierarchyProvider",
    "textDocument/prepareTypeHierarchy" => "typeHierarchyProvider",
    "textDocument/moniker" => "monikerProvider",
    "textDocument/inlineValue" => "inlineValueProvider",
    "textDocument/inlineCompletion" => "inlineCompletionProvider",
    "textDocument/diagnostic" => "diagnosticProvider")

function provides(ep, method)
    provider = get(PROVIDERS, method, nothing)
    provider === nothing && return true
    v = get(ep.capabilities, provider, nothing)
    return v !== nothing && v !== false
end

option(s::Server, key, default) = get(s.options, key, default)

function julia_ls_command(s::Server)
    configured = get(s.options, "juliaLanguageServer", get(ENV, "VJL_LSP_JULIA_LS", nothing))
    configured === false && return nothing
    configured isa AbstractVector && return isempty(configured) ? nothing : Cmd(String.(configured))
    if configured isa AbstractString
        configured in ("", "none", "off", "false") && return nothing
        return Cmd(String.(split(configured)))
    end
    project = joinpath(ROOT, "lsp", "julia-ls")
    julia_ls_installed(project) || return nothing
    code = "using LanguageServer; runserver(stdin, stdout, ARGS[1])"
    return `$(julia_executable()) --project=$project --startup-file=no --history-file=no -e $code $(joinpath(ROOT, "compiler"))`
end

function julia_ls_installed(project)
    manifest = joinpath(project, "Manifest.toml")
    isfile(manifest) || return false
    entries = get(get(Base.parsed_toml(manifest), "deps", Dict{String,Any}()), "LanguageServer", nothing)
    entries isa AbstractVector && !isempty(entries) || return false
    entry = first(entries)
    haskey(entry, "uuid") && haskey(entry, "git-tree-sha1") || return false
    slug = Base.version_slug(Base.UUID(entry["uuid"]), Base.SHA1(entry["git-tree-sha1"]))
    return any(depot -> isdir(joinpath(depot, "packages", "LanguageServer", slug)), DEPOT_PATH)
end

function lean_ls_command(s::Server)
    configured = get(s.options, "leanServer", get(ENV, "VJL_LSP_LEAN", nothing))
    configured === false && return nothing
    configured isa AbstractVector && return isempty(configured) ? nothing : editor_search_path(Cmd(String.(configured)))
    if configured isa AbstractString
        configured in ("", "none", "off", "false") && return nothing
        return editor_search_path(Cmd(String.(split(configured))))
    end
    lake = lean_command()
    lake === nothing && return nothing
    if !isdir(joinpath(ROOT, ".lake", "packages", "mathlib"))
        log_message(s, "vjl-lsp: Lean features are off, because Lean's packages are not installed in $ROOT; run scripts/install.sh there"; type = 3)
        return nothing
    end
    @async try
        lean_environment(lake)
    catch e
        log_message(s, "vjl-lsp: `lake env` failed: " * sprint(showerror, e); type = 3)
    end
    return editor_search_path(`$lake serve`)
end

function editor_search_path(cmd::Cmd)
    path = join(filter(!isempty, [get(ENV, "LEAN_PATH", ""), VJL.editor_library()]), ':')
    return addenv(Cmd(cmd; dir = ROOT), "LEAN_PATH" => path)
end

function start_downstream(s::Server, name, cmd, params, timeout)
    cmd === nothing && return nothing
    ep = try
        spawn_endpoint(name, cmd)
    catch e
        log_message(s, "vjl-lsp: cannot start the $name server: " * sprint(showerror, e); type = 2)
        return nothing
    end
    @async listen_endpoint((ep, msg) -> downstream_message(s, ep, msg), ep)
    response = request(ep, "initialize", params; timeout)
    if response === nothing || haskey(response, "error")
        log_message(s, "vjl-lsp: the $name server did not initialize: " * json(response); type = 2)
        stop_endpoint(ep)
        return nothing
    end
    ep.capabilities = something(capability(response, "result", "capabilities"), Dict{String,Any}())
    return ep
end

function own_capabilities()
    return Dict{String,Any}(
        "textDocumentSync" => Dict{String,Any}("openClose" => true, "change" => 2, "save" => Dict("includeText" => false)),
        "hoverProvider" => true,
        "completionProvider" => Dict{String,Any}("triggerCharacters" => ["@", "«", "_", "."], "resolveProvider" => true),
        "definitionProvider" => true,
        "codeActionProvider" => Dict{String,Any}("codeActionKinds" => ["quickfix", "refactor", "source"], "resolveProvider" => true),
        "codeLensProvider" => Dict{String,Any}("resolveProvider" => false),
        "inlayHintProvider" => true,
        "executeCommandProvider" => Dict{String,Any}("commands" => copy(VJL_COMMANDS)))
end

function merge_capabilities!(caps, other)
    other isa AbstractDict || return caps
    for (k, v) in other
        if k == "completionProvider" && v isa AbstractDict
            union!(caps[k]["triggerCharacters"], something(get(v, "triggerCharacters", nothing), []))
        elseif k == "executeCommandProvider" && v isa AbstractDict
            union!(caps[k]["commands"], something(get(v, "commands", nothing), []))
        elseif k == "textDocumentSync"
            continue
        elseif !haskey(caps, k)
            caps[k] = v
        end
    end
    return caps
end

function initialize(s::Server, params)
    s.client_capabilities = something(get(params, "capabilities", nothing), Dict{String,Any}())
    options = get(params, "initializationOptions", nothing)
    options isa AbstractDict && (s.options = options)
    downstream = copy(params)
    delete!(downstream, "initializationOptions")
    downstream["processId"] = getpid()
    julia_task = @async start_downstream(s, "julia", julia_ls_command(s), downstream, option(s, "juliaTimeout", 180))
    lean_task = @async start_downstream(s, "lean", lean_ls_command(s), downstream, option(s, "leanTimeout", 60))
    s.julia = fetch(julia_task)
    s.lean = fetch(lean_task)
    caps = own_capabilities()
    s.lean === nothing || merge_capabilities!(caps, s.lean.capabilities)
    s.julia === nothing || merge_capabilities!(caps, s.julia.capabilities)
    return Dict{String,Any}("capabilities" => caps,
                            "serverInfo" => Dict("name" => "vjl-lsp", "version" => VERSION_STRING),
                            "vjl" => Dict("julia" => s.julia !== nothing, "lean" => s.lean !== nothing))
end

function downstream_message(s::Server, ep::Endpoint, msg)
    method = get(msg, "method", "")
    if haskey(msg, "id")
        id = Base.@lock s.lock "$(ep.name)-$(s.next_id += 1)"
        Base.@lock s.lock s.forwarded[id] = (ep, msg["id"])
        send_client(s, Dict{String,Any}("jsonrpc" => "2.0", "id" => id, "method" => method, "params" => get(msg, "params", nothing)))
    elseif method == "textDocument/publishDiagnostics"
        p = msg["params"]
        set_diagnostics!(s, p["uri"], ep.name, something(get(p, "diagnostics", nothing), []))
    else
        method == "\$/lean/fileProgress" && lean_progress(s, msg["params"])
        send_client(s, msg)
    end
end

function set_diagnostics!(s::Server, uri, source, list)
    Base.@lock s.lock begin
        get!(Dict{String,Any}, s.diagnostics, uri)[source] = list
    end
    publish_diagnostics(s, uri)
end

function publish_diagnostics(s::Server, uri)
    all = Any[]
    Base.@lock s.lock begin
        for (_, list) in sort!(collect(get(s.diagnostics, uri, Dict{String,Any}())); by = first)
            append!(all, list)
        end
    end
    notify_client(s, "textDocument/publishDiagnostics", Dict{String,Any}("uri" => uri, "diagnostics" => all))
end

function forward_notification(s::Server, ep, msg)
    ep === nothing && return
    method = msg["method"]
    uri = capability(msg, "params", "textDocument", "uri")
    if ep === s.lean && uri !== nothing && method != "textDocument/didOpen"
        uri in s.lean_open || return
        method == "textDocument/didClose" && delete!(s.lean_open, uri)
    end
    sync = capability(ep.capabilities, "textDocumentSync")
    full = sync == 1 || capability(sync, "change") == 1
    if method == "textDocument/didChange" && full
        doc = s.docs[msg["params"]["textDocument"]["uri"]]
        params = Dict{String,Any}("textDocument" => msg["params"]["textDocument"], "contentChanges" => [Dict("text" => doc.text)])
        notify(ep, method, params)
    else
        send(ep, msg)
    end
end

function handle_notification(s::Server, msg)
    method = msg["method"]
    params = get(msg, "params", nothing)
    if method == "initialized"
        for ep in (s.julia, s.lean)
            ep === nothing || send(ep, msg)
        end
    elseif method == "exit"
        s.exited = true
        for ep in (s.julia, s.lean)
            ep === nothing || (send(ep, msg); stop_endpoint(ep))
        end
        stop_worker!(s.worker)
    elseif method == "textDocument/didOpen"
        td = params["textDocument"]
        uri = td["uri"]
        doc = Document(uri, get(td, "languageId", ""), td["version"], td["text"])
        s.docs[uri] = doc
        opened(s, doc, msg)
    elseif method == "textDocument/didChange"
        uri = params["textDocument"]["uri"]
        doc = get(s.docs, uri, nothing)
        if doc !== nothing
            for change in params["contentChanges"]
                apply_change!(doc, change)
            end
            doc.version = something(get(params["textDocument"], "version", nothing), doc.version + 1)
            forward_notification(s, endpoint_for(s, uri), msg)
            changed(s, doc)
        end
    elseif method == "textDocument/didSave"
        uri = params["textDocument"]["uri"]
        forward_notification(s, endpoint_for(s, uri), msg)
        doc = get(s.docs, uri, nothing)
        doc === nothing || saved(s, doc)
    elseif method == "textDocument/didClose"
        uri = params["textDocument"]["uri"]
        forward_notification(s, endpoint_for(s, uri), msg)
        delete!(s.docs, uri)
        Base.@lock s.lock begin
            delete!(s.diagnostics, uri)
            delete!(s.evaluations, uri)
            delete!(s.syntax, uri)
            delete!(s.goals, uri)
        end
        notify_client(s, "textDocument/publishDiagnostics", Dict{String,Any}("uri" => uri, "diagnostics" => Any[]))
    elseif method == "\$/cancelRequest"
        mapped = Base.@lock s.lock get(s.client_requests, params["id"], nothing)
        mapped === nothing || notify(mapped[1], method, Dict("id" => mapped[2]))
    elseif startswith(method, "textDocument/") && params isa AbstractDict && haskey(params, "textDocument")
        forward_notification(s, endpoint_for(s, params["textDocument"]["uri"]), msg)
    else
        for ep in (s.julia, s.lean)
            ep === nothing || send(ep, msg)
        end
    end
end

function open_in_lean(s::Server, doc::Document)
    s.lean === nothing && return
    haskey(s.docs, doc.uri) || return
    push!(s.lean_open, doc.uri)
    notify(s.lean, "textDocument/didOpen", Dict{String,Any}("textDocument" => Dict{String,Any}(
        "uri" => doc.uri, "languageId" => doc.language, "version" => doc.version, "text" => doc.text)))
end

function opened(s::Server, doc::Document, msg)
    lang = language_of(doc.uri)
    if lang === :lean
        @async begin
            try
                prepare_proof(s, doc)
            catch e
                log_message(s, "vjl-lsp: preparing $(doc.path): " * sprint(showerror, e); type = 2)
            end
            open_in_lean(s, doc)
        end
    else
        forward_notification(s, endpoint_for(s, doc.uri), msg)
    end
    lang === :julia && schedule_analysis(s, doc; delay = 0.0)
end

changed(s::Server, doc::Document) = language_of(doc.uri) === :julia && schedule_analysis(s, doc; delay = option(s, "debounce", 0.8))

function saved(s::Server, doc::Document)
    if language_of(doc.uri) === :julia
        schedule_analysis(s, doc; delay = 0.0)
        @async try
            regenerate_for_source(s, doc)
        catch e
            log_message(s, "vjl-lsp: regenerating for $(doc.path): " * sprint(showerror, e); type = 2)
        end
    elseif language_of(doc.uri) === :lean
        dir = package_proof_directory(doc.path)
        dir === nothing || @async try
            reprepare_package(s, dir, doc)
        catch e
            log_message(s, "vjl-lsp: rebuilding the modules of $(dir): " * sprint(showerror, e); type = 2)
        end
    end
end

function handle_response(s::Server, msg)
    id = msg["id"]
    if id isa AbstractString
        ch = Base.@lock s.lock pop!(s.responses, id, nothing)
        if ch !== nothing
            isready(ch) || put!(ch, msg)
            return
        end
        target = Base.@lock s.lock pop!(s.forwarded, id, nothing)
        if target !== nothing
            ep, original = target
            reply = Dict{String,Any}("jsonrpc" => "2.0", "id" => original)
            haskey(msg, "error") ? (reply["error"] = msg["error"]) : (reply["result"] = get(msg, "result", nothing))
            send(ep, reply)
        end
    end
end

function forward_request(s::Server, ep, msg; timeout = 600)
    ep === nothing && return nothing
    id, ch = start_request(ep, msg["method"], get(msg, "params", nothing))
    Base.@lock s.lock s.client_requests[msg["id"]] = (ep, id)
    try
        return await_response(ch, timeout)
    finally
        Base.@lock s.lock delete!(s.client_requests, msg["id"])
    end
end

downstream_result(r) = r isa AbstractDict && !haskey(r, "error") ? get(r, "result", nothing) : nothing

function handle_request(s::Server, msg)
    id = msg["id"]
    method = msg["method"]
    params = get(msg, "params", nothing)
    try
        if method == "initialize"
            respond(s, id, initialize(s, params))
        elseif method == "shutdown"
            s.shutdown = true
            tasks = [@async request(ep, "shutdown", nothing; timeout = 10) for ep in (s.julia, s.lean) if ep !== nothing]
            foreach(wait, tasks)
            respond(s, id, nothing)
        elseif method == "textDocument/hover"
            respond(s, id, hover(s, msg))
        elseif method == "textDocument/completion"
            respond(s, id, completion(s, msg))
        elseif method == "completionItem/resolve"
            respond(s, id, resolve_item(s, msg, "completionItem/resolve"))
        elseif method == "codeAction/resolve"
            respond(s, id, resolve_item(s, msg, "codeAction/resolve"))
        elseif method == "textDocument/definition"
            respond(s, id, definition(s, msg))
        elseif method == "textDocument/codeAction"
            respond(s, id, code_actions(s, msg))
        elseif method == "textDocument/codeLens"
            respond(s, id, code_lenses(s, msg))
        elseif method == "textDocument/inlayHint"
            respond(s, id, inlay_hints(s, msg))
        elseif method == "workspace/executeCommand"
            command = params["command"]
            if command in VJL_COMMANDS
                respond(s, id, execute_command(s, command, something(get(params, "arguments", nothing), []); token = get(params, "workDoneToken", nothing)))
            else
                ep = s.lean !== nothing && command in something(capability(s.lean.capabilities, "executeCommandProvider", "commands"), []) ? s.lean : s.julia
                pass_through(s, id, forward_request(s, ep, msg))
            end
        elseif method == "workspace/symbol"
            results = [@async downstream_result(forward_request(s, ep, msg; timeout = 30)) for ep in (s.julia, s.lean) if ep !== nothing]
            respond(s, id, reduce(vcat, (something(fetch(t), []) for t in results); init = Any[]))
        else
            uri = capability(params, "textDocument", "uri")
            ep = uri === nothing ? something(s.lean, s.julia, Some(nothing)) : endpoint_for(s, uri)
            if ep === nothing || !provides(ep, method)
                respond(s, id, nothing)
            else
                pass_through(s, id, forward_request(s, ep, msg))
            end
        end
    catch e
        log_message(s, "vjl-lsp: $method failed: " * sprint(showerror, e, catch_backtrace()); type = 1)
        respond_error(s, id, -32603, "vjl-lsp: $method failed: " * sprint(showerror, e))
    end
end

function pass_through(s::Server, id, response)
    if response === nothing
        respond(s, id, nothing)
    elseif haskey(response, "error")
        send_client(s, Dict{String,Any}("jsonrpc" => "2.0", "id" => id, "error" => response["error"]))
    else
        respond(s, id, get(response, "result", nothing))
    end
end

function dispatch(s::Server, msg)
    if haskey(msg, "method")
        if haskey(msg, "id")
            if msg["method"] in ("initialize", "shutdown")
                handle_request(s, msg)
            else
                @async handle_request(s, msg)
            end
        else
            handle_notification(s, msg)
        end
    elseif haskey(msg, "id")
        handle_response(s, msg)
    end
end

function serve(input::IO = stdin, output::IO = stdout)
    s = Server(output)
    while !s.exited
        msg = try
            read_message(input)
        catch e
            e isa EOFError && break
            log_message(s, "vjl-lsp: unreadable message: " * sprint(showerror, e); type = 1)
            continue
        end
        msg === nothing && break
        msg isa AbstractDict || continue
        try
            dispatch(s, msg)
        catch e
            log_message(s, "vjl-lsp: " * sprint(showerror, e, catch_backtrace()); type = 1)
        end
    end
    s.exited || handle_notification(s, Dict{String,Any}("method" => "exit"))
    return s.shutdown ? 0 : 1
end

function main(args = ARGS)
    "--version" in args && (println("vjl-lsp ", VERSION_STRING); return 0)
    output = fdio(ccall(:dup, Cint, (Cint,), 1), true)
    redirect_stdout(stderr)
    return serve(stdin, output)
end
