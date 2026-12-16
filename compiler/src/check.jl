# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const MESSAGE_HEAD = r"^(.+?):(\d+):(\d+): (error|warning|info)(?:\([^)\n]*\))?: "
const CASE_HEAD = r"^\s*(?:·\s*)?case'?\s+(«[^»]*»|[^\s=|«]+)"
const DECLARATION_HEAD = r"^(?:@\[[^\]]*\]\s*)?(?:(?:private|protected|noncomputable|partial|nonrec|unsafe)\s+)*(theorem|lemma|def|abbrev|instance|example|structure|inductive|class|opaque|axiom|vjl_[a-z_]+)(?:\s+(«[^»]*»|[^\s:({\[]+))?"

struct LeanMessage
    unit::String
    line::Int
    severity::String
    path::String
end

mutable struct MessageReport
    io::IO
    indent::Bool
    all::Bool
    files::Dict{String,String}
    sources::Dict{String,String}
    display::Dict{String,String}
    goals::Dict{String,Vector{String}}
    raw::Dict{String,Vector{String}}
    current::Union{Nothing,LeanMessage}
    lines::Vector{String}
    shown::Set{Tuple{String,String}}
    errors::Vector{Tuple{String,String,Vector{String}}}
    hidden::Dict{String,Int}
end

display_path(path) = (r = relpath(path); startswith(r, "..") ? path : r)

function MessageReport(io, sources, modules, origins; indent = true, all = false)
    paths = Dict(m => module_file(sources, m, ".lean") for m in modules)
    display = Dict(m => haskey(origins, m) ? display_path(origins[m]) : "<automatic proof>" for m in modules)
    return MessageReport(io, indent, all, Dict(p => m for (m, p) in paths), paths, display, Dict(), Dict(),
                         nothing, String[], Set{Tuple{String,String}}(), [], Dict())
end

unit_label(r::MessageReport, unit) = unit == "Proof" ? basename(r.display[unit]) : unit

function show_text(r::MessageReport, text)
    r.indent ? println(r.io, "  ", indented(text)) : println(r.io, rstrip(text))
end

function message_line!(r::MessageReport, line::AbstractString)
    line == "\0" && return finish_message!(r)
    head = match(MESSAGE_HEAD, line)
    if head !== nothing && haskey(r.files, head[1])
        finish_message!(r)
        r.current = LeanMessage(r.files[head[1]], parse(Int, head[2]), head[4], head[1])
    elseif isnothing(r.current)
        return show_text(r, line)
    end
    push!(r.lines, line)
    push!(get!(Vector{String}, r.raw, r.current.unit), line)
    return r
end

function goal_lines(text)
    goals = String[]
    blocks = Tuple{Int,String}[]
    declaration = ""
    for line in split(text, '\n')
        body = lstrip(line)
        if !isempty(body) && !startswith(body, "--")
            indent = length(line) - length(body)
            while !isempty(blocks) && indent <= first(last(blocks))
                pop!(blocks)
            end
            d = indent == 0 ? match(DECLARATION_HEAD, line) : nothing
            d === nothing || (declaration = something(d[2], d[1]))
            c = match(CASE_HEAD, line)
            c === nothing || push!(blocks, (indent, strip(c[1], ['«', '»'])))
        end
        push!(goals, isempty(blocks) ? declaration : last(last(blocks)))
    end
    return goals
end

function message_goal(r::MessageReport, m::LeanMessage)
    goals = get!(r.goals, m.unit) do
        isfile(r.sources[m.unit]) ? goal_lines(read(r.sources[m.unit], String)) : String[]
    end
    return 1 <= m.line <= length(goals) ? goals[m.line] : ""
end

function error_kind(text)
    head = first(split(replace(text, MESSAGE_HEAD => ""; count = 1), '\n'))
    quoted = false
    stop = lastindex(head)
    for (i, c) in pairs(head)
        c == '`' && (quoted = !quoted)
        if !quoted && c in (':', ';', ',')
            stop = prevind(head, i)
            break
        end
    end
    kind = replace(strip(SubString(head, 1, stop)), r"«[^»]*»" => "«…»")
    kind = rstrip(replace(kind, r"\b(identifier|constant|token|namespace)\s+(`[^`]*`|'[^']*')$" => s"\1"), '.')
    return isempty(kind) ? "error" : String(kind)
end

function hidden_message(m::LeanMessage, text)
    m.severity == "error" && return nothing
    occursin(r"^`[^`]*` has been deprecated", replace(text, MESSAGE_HEAD => ""; count = 1)) && return "deprecation"
    occursin(r"This linter can be disabled with `set_option linter\.", text) && return "linter"
    return nothing
end

counted(n, word) = "$n $word" * (n == 1 ? "" : "s")

function finish_message!(r::MessageReport)
    m = r.current
    isnothing(m) && return r
    text = join(r.lines, '\n')
    r.current = nothing
    empty!(r.lines)
    hidden = hidden_message(m, text)
    hidden === nothing || (r.hidden[hidden] = get(r.hidden, hidden, 0) + 1)
    shown = r.all || hidden === nothing
    if m.severity == "error"
        goal = message_goal(r, m)
        listed = String[strip(c[1], ['«', '»']) for c in eachmatch(r"(?m)^case («[^»]*»|\S+)", text)]
        push!(r.errors, (m.unit, error_kind(text), isempty(listed) ? [goal] : listed))
        shown = shown && (r.all || !((m.unit, goal) in r.shown))
        push!(r.shown, (m.unit, goal))
    end
    shown && show_text(r, r.display[m.unit] * SubString(text, ncodeunits(m.path) + 1))
    flush(r.io)
    return r
end

function report_summary(r::MessageReport, hint)
    lines = String[]
    units = unique(first.(r.errors))
    if !isempty(units)
        goals = unique((u, g) for (u, _, gs) in r.errors for g in gs)
        push!(lines, "$(counted(length(r.errors), "error")) in $(counted(length(goals), "goal")) of $(counted(length(units), "module"))$(r.all ? "" : "; the first error of each goal is shown"):")
        for unit in units
            errors = filter(e -> e[1] == unit, r.errors)
            kinds = Dict{String,Int}()
            foreach(e -> kinds[e[2]] = get(kinds, e[2], 0) + 1, errors)
            listed = join(("$k $n" for (k, n) in sort!(collect(kinds); by = p -> (-p[2], p[1]))), ", ")
            count = length(unique(g for e in errors for g in e[3]))
            push!(lines, "  $(unit_label(r, unit)): $(counted(length(errors), "error")) in $(counted(count, "goal")) ($listed)")
        end
    end
    total = sum(values(r.hidden); init = 0)
    if total > 0 && !r.all
        parts = String[]
        haskey(r.hidden, "deprecation") && push!(parts, counted(r.hidden["deprecation"], "deprecation warning"))
        haskey(r.hidden, "linter") && push!(parts, "$(r.hidden["linter"]) from linters")
        push!(lines, "$(counted(total, "message")) not shown ($(join(parts, ", "))); $hint shows them")
    end
    return lines
end

function report_text(out, sources, modules, origins)
    r = MessageReport(IOBuffer(), sources, modules, origins; indent = false)
    foreach(line -> message_line!(r, line), split(out, '\n'))
    finish_message!(r)
    foreach(line -> println(r.io, line), report_summary(r, "`vjl check --all`"))
    return rstrip(String(take!(r.io)))
end

check_cache(source, proof) = check_cache_dir(module_name(source), abspath(source), proof)

cache_root() = get(ENV, "VJL_CACHE", joinpath(ROOT, ".lake", "check"))

function check_cache_dir(name, source, proof)
    digest = bytes2hex(sha256(source * "\n" * (isnothing(proof) ? "" : abspath(proof))))
    root = cache_root()
    dir = joinpath(root, name * "-" * digest[1:16])
    try
        touch(joinpath(mkpath(dir), "used"))
        for old in readdir(root; join = true)
            occursin(r"-[0-9a-f]{16}$", old) || continue
            stamp = joinpath(old, "used")
            isfile(stamp) && mtime(stamp) < time() - 7 * 86400 && rm(old; recursive = true, force = true)
        end
        return dir
    catch e
        e isa Base.IOError || e isa SystemError || rethrow()
        println(stderr, "vjl: builds are not kept between checks, because $root is not writable (see VJL_CACHE)")
        return mktempdir()
    end
end

function check_identity(sysroot, leanpath)
    io = IOBuffer()
    println(io, sysroot, '\n', join(leanpath, ':'), '\n', get(ENV, "VJL_CASE_MAP", ""))
    println(io, library_input(library_sources(ROOT), PinnedLean(sysroot, nothing)))
    manifest = joinpath(ROOT, "lake-manifest.json")
    isfile(manifest) && write(io, read(manifest))
    return bytes2hex(sha256(take!(io)))
end

function module_keys(sources, modules, imports, identity, gen)
    keys = Dict{String,String}()
    for m in modules
        io = IOBuffer()
        println(io, identity, '\n', m)
        haskey(imports, m) || println(io, gen.key)
        for dep in get(imports, m, String[])
            println(io, dep, ' ', dep == gen.unit ? gen.key : get(keys, dep, ""))
        end
        write(io, read(module_file(sources, m, ".lean")))
        keys[m] = bytes2hex(sha256(take!(io)))
    end
    return keys
end

stored(cache, unit, key, ext) = joinpath(cache, "store", unit, key * ext)

function link_file(source, target)
    mkpath(dirname(target))
    try
        hardlink(source, target)
    catch
        cp(source, target; force = true)
    end
end

function restore!(cache, unit, key, root; link = link_file)
    source = stored(cache, unit, key, ".olean")
    isfile(source) || return false
    try
        link(source, module_file(root, unit, ".olean"))
        return true
    catch e
        e isa Base.IOError || e isa SystemError || e isa ArgumentError || rethrow()
        return false
    end
end

refer(source, target) = (mkpath(dirname(target)); symlink(source, target))

function store!(cache, unit, key, root, log)
    dir = mkpath(joinpath(cache, "store", unit))
    temp = tempname(dir)
    try
        write(temp * ".log", log)
        mv(temp * ".log", joinpath(dir, key * ".log"); force = true)
        link_file(module_file(root, unit, ".olean"), temp * ".olean")
        mv(temp * ".olean", joinpath(dir, key * ".olean"); force = true)
        foreach(file -> startswith(file, key * ".") || rm(joinpath(dir, file); force = true), readdir(dir))
    catch e
        e isa Base.IOError || e isa SystemError || e isa ArgumentError || rethrow()
    end
end

function replay!(r::MessageReport, cache, unit, key, sources)
    log = stored(cache, unit, key, ".log")
    text = isfile(log) ? read(log, String) : ""
    isempty(text) && return
    foreach(line -> message_line!(r, replace(line, '\0' => sources)), split(text, '\n'))
    finish_message!(r)
end

function import_closure(target, imports, modules)
    needed = Set([target])
    for m in reverse(modules)
        m in needed && union!(needed, get(imports, m, String[]))
    end
    return filter(in(needed), modules)
end

function selected_module(target, modules, origins)
    target in modules && return target
    if isfile(target)
        for m in modules
            haskey(origins, m) && isfile(origins[m]) && realpath(origins[m]) == realpath(target) && return m
        end
    end
    locals = filter(!=("Proof"), modules)
    throw(Failure("error", "the proof has no module $target; " *
                           (isempty(locals) ? "it imports no local modules" : "its modules are " * join(locals, ", "))))
end

function stream_lines(f, cmd::Cmd)
    pipe = Pipe()
    proc = run(pipeline(ignorestatus(cmd); stdout = pipe, stderr = pipe); wait = false)
    close(pipe.in)
    foreach(f, eachline(pipe))
    wait(proc)
    return proc.termsignal == 0 ? proc.exitcode : 128 + proc.termsignal
end

function check(source::String, proof::Union{Nothing,String}; target = nothing, all = false)
    program, ctx = phase(() -> compile_file(source), "Julia lowering and contract translation")
    return check_program(module_name(source), program, ctx, proof, check_cache(source, proof); target, all)
end

function check_program(name, program, ctx, proof, cache; target = nothing, all = false, local_roots = nothing, publish = nothing)
    leanpath, sysroot, _ = phase(() -> lean_environment(ctx.spec_imports; editor = true), "Lean toolchain and library build")
    lean = joinpath(sysroot, "bin", "lean")
    isolated = Sys.which("bwrap") !== nothing && first(sandboxed(["true"], leanpath, sysroot)) == 0
    isolated || println(stderr, "warning: the sandbox cannot start (see `vjl doctor`), so the proof runs with your permissions")
    mktempdir(cache) do work
        identity = check_identity(sysroot, leanpath)
        gen = (unit = "Gen.$name", key = bytes2hex(sha256(identity * "\n" * program)))
        generated = mkpath(joinpath(work, "gen"))
        if !restore!(cache, gen.unit, gen.key, generated)
            code, out = phase(() -> build_program(lean, generated, name, program, leanpath), "trusted Gen.$name")
            code == 0 || (println("  ", indented(out)); return 1)
            store!(cache, gen.unit, gen.key, generated, "")
        end
        text = isnothing(proof) ? Base.invokelatest(automatic_proof, name, ctx) : read(proof, String)
        sources, modules, imports, origins = proof_modules(work, text, proof, [generated; leanpath], sysroot, lean; isolated, local_roots)
        keys = module_keys(sources, modules, imports, identity, gen)
        selected = isnothing(target) ? modules : import_closure(selected_module(target, modules, origins), imports, modules)
        isnothing(publish) || filter!(!=("Proof"), selected)
        report = MessageReport(stdout, sources, modules, origins; all)
        store = mkpath(joinpath(cache, "store"))
        objects = mkpath(joinpath(work, "objects"))
        stale = String[]
        for m in selected
            if restore!(cache, m, keys[m], objects; link = refer)
                (isnothing(target) || m == last(selected)) && replay!(report, cache, m, keys[m], sources)
            else
                push!(stale, m)
                mkpath(dirname(module_file(objects, m, ".olean")))
            end
        end
        built(m) = (path = module_file(objects, m, ".olean"); isfile(path) && !islink(path))
        code = 0
        if !isempty(stale)
            exporter, exporter_file = proof_exporter(lean)
            native = isfile(DYNLIB)
            flags = [native ? ["--load-dynlib=" * DYNLIB] : String[]; "--incremental"]
            cmd = [exporter; "--elaborate"; flags; sources; objects; stale]
            path = [generated; leanpath; objects]
            command = if isolated
                readable = native ? [exporter_file, sources, DYNLIB, store] : [exporter_file, sources, store]
                sandbox_command(cmd, path, sysroot; writable = objects, readable, case_map = case_map_file())
            else
                addenv(Cmd(cmd), "LEAN_PATH" => join(path, ':'), "LEAN_SYSROOT" => sysroot)
            end
            code = phase(() -> stream_lines(line -> message_line!(report, line), command), "proof modules")
            finish_message!(report)
        end
        for m in filter(built, stale)
            store!(cache, m, keys[m], objects, replace(join(get(report.raw, m, String[]), '\n'), sources => "\0"))
        end
        isnothing(publish) || publish_modules(publish, cache, selected, keys)
        unchecked = [unit_label(report, m) for m in stale if !built(m) && !any(e -> e[1] == m, report.errors)]
        foreach(line -> println("  ", line), report_summary(report, "`--all`"))
        isempty(unchecked) || println("  not checked, because an import does not compile: ", join(unchecked, ", "))
        code == 0 && (println("ok (not a verdict: run `vjl verify`)"); return 0)
        code == 1 && (println(isnothing(target) ? "the proof" : unit_label(report, last(selected)), " does not compile (not a verdict)"); return 1)
        code == 124 && throw(Failure("infrastructure-error", "Lean exceeded the time limit"))
        throw(Failure("infrastructure-error", "Lean stopped with exit status $code"))
    end
end

function publish_modules(dir, cache, modules, keys)
    for m in modules
        target = module_file(dir, m, ".olean")
        rm(target; force = true)
        source = stored(cache, m, keys[m], ".olean")
        isfile(source) && link_file(source, target)
    end
end

function check_files(args)
    parsed = check_arguments(args)
    return isnothing(parsed) ? String[] : filter(!isnothing, [parsed[1], parsed[2]])
end

function check_arguments(args)
    rest = filter(!=("--all"), args)
    k = findfirst(==("--module"), rest)
    target = isnothing(k) || k == length(rest) ? nothing : rest[k+1]
    isnothing(k) || deleteat!(rest, k:min(k + 1, length(rest)))
    length(rest) in (1, 2) && (isnothing(k) || !isnothing(target) && length(rest) == 2) || return nothing
    return rest[1], get(rest, 2, nothing), target, "--all" in args
end
