# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct UnitResult
    unit::Unit
    status::Symbol
    message::String
    functions::Vector{Tuple{String,String}}
    used::Vector{LibrarySpec}
    cached::Bool
    ctx::Any
    program::Union{Nothing,String}
end

function package_signature(@nospecialize(sig))
    T = sig.parameters[1]
    callee = T <: Function && Base.issingletontype(T) ? qualified_name(T.instance) : "(::$T)"
    return callee * "(" * join(("::$P" for P in sig.parameters[2:end]), ", ") * ")"
end

function package_path(pkg::PackageInfo, path::AbstractString)
    r = relpath(path, pkg.dir)
    return startswith(r, "..") ? display_path(path) : r
end

method_place(pkg::PackageInfo, m::Method) = package_path(pkg, source_file(m)) * ":" * string(m.line)

function strip_lean_comments(text)
    out = IOBuffer()
    depth, i = 0, firstindex(text)
    while i <= lastindex(text)
        c = text[i]
        n = nextind(text, i)
        d = n <= lastindex(text) ? text[n] : '\0'
        if c == '/' && d == '-'
            depth += 1
            i = nextind(text, n)
        elseif depth > 0 && c == '-' && d == '/'
            depth -= 1
            i = nextind(text, n)
        elseif depth > 0
            i = n
        elseif c == '-' && d == '-'
            while i <= lastindex(text) && text[i] != '\n'
                i = nextind(text, i)
            end
        else
            print(out, c)
            i = n
        end
    end
    return String(take!(out))
end

function header_imports(text)
    found = String[]
    tokens = split(strip_lean_comments(text))
    k = 1
    while k <= length(tokens)
        t = tokens[k]
        if t == "import"
            k += 1
            while k <= length(tokens) && tokens[k] in ("all", "runtime")
                k += 1
            end
            k <= length(tokens) && push!(found, String(tokens[k]))
        elseif !(t in ("prelude", "module", "public", "private", "meta"))
            break
        end
        k += 1
    end
    return found
end

function proof_closure(text, local_roots)
    seen = Dict{String,String}()
    pending = header_imports(text)
    while !isempty(pending)
        dep = pop!(pending)
        haskey(seen, dep) && continue
        location = proof_location(local_roots, dep)
        location === nothing && continue
        body = read(location[2], String)
        seen[dep] = body
        append!(pending, header_imports(body))
    end
    return sort!(collect(seen))
end

const SOURCE_DIGEST = Ref{String}("")

function source_digest()
    isempty(SOURCE_DIGEST[]) || return SOURCE_DIGEST[]
    io = IOBuffer()
    for dir in (joinpath(ROOT, "compiler", "src"), joinpath(ROOT, "contracts", "src"))
        for file in sort!(readdir(dir))
            endswith(file, ".jl") && println(io, file, ' ', bytes2hex(sha256(read(joinpath(dir, file)))))
        end
    end
    sources = library_sources(ROOT)
    for name in sort!(collect(keys(sources)))
        println(io, name, ' ', bytes2hex(sha256(sources[name])))
    end
    for file in ("lean-toolchain", "lake-manifest.json", "lakefile.toml")
        path = joinpath(ROOT, file)
        isfile(path) && println(io, file, ' ', bytes2hex(sha256(read(path))))
    end
    return SOURCE_DIGEST[] = bytes2hex(sha256(take!(io)))
end

function verdict_key(unit::Unit, program, proof, text, local_roots)
    io = IOBuffer()
    println(io, "vjl-verdict-1\n", source_digest(), '\n', VERSION, '\n', unit.name)
    println(io, "program ", bytes2hex(sha256(program)))
    println(io, "proof ", proof === nothing ? "automatic" : "file", ' ', bytes2hex(sha256(text)))
    for (name, body) in proof_closure(text, local_roots)
        println(io, "import ", name, ' ', bytes2hex(sha256(body)))
    end
    return bytes2hex(sha256(take!(io)))
end

verdict_file(key) = joinpath(cache_root(), "verdicts", key[1:2], key)

function cached_verdict(key)
    path = verdict_file(key)
    return isfile(path) && readchomp(path) == "verified $key"
end

function record_verdict(key)
    path = verdict_file(key)
    try
        mkpath(dirname(path))
        temp = tempname(dirname(path))
        write(temp, "verified $key\n")
        mv(temp, path; force = true)
    catch e
        e isa Base.IOError || e isa SystemError || e isa ArgumentError || rethrow()
    end
end

function package_proof_roots(session::Session, pkg::PackageInfo)
    roots = Tuple{String,String}[]
    own = joinpath(pkg.dir, "vjl")
    isdir(own) && push!(roots, (pkg.name, realpath(own)))
    for owner in unique(last.(session.contract_modules))
        dep = package_info(session, owner)
        dep === nothing || dep.mod === pkg.mod || !isdir(joinpath(dep.dir, "vjl")) ||
            push!(roots, (dep.name, realpath(joinpath(dep.dir, "vjl"))))
    end
    push!(roots, ("", realpath(joinpath(ROOT, "proofs"))))
    return roots
end

function compile_unit(session::Session, unit::Unit)
    ctx = Base.invokelatest(compile_module, unit.package.mod; package = PackageScope(session, unit))
    return Base.invokelatest(emit, ctx, unit.name), ctx
end

function unit_functions(unit::Unit, ctx)
    return unique([(package_signature(fn.sig), method_place(unit.package, which(fn.sig))) for fn in ctx.fns if hascontract(fn)])
end

function used_contracts(ctx)
    return [ctx.library[k + 1] for k in reached_library(ctx)]
end

function verify_unit(session::Session, unit::Unit; cache = true)
    result = UnitResult(unit, :rejected, "", Tuple{String,String}[], LibrarySpec[], false, nothing, nothing)
    try
        program, ctx = phase(() -> compile_unit(session, unit), "Julia lowering of $(unit.name)")
        result.ctx, result.program = ctx, program
        result.functions = unit_functions(unit, ctx)
        result.used = used_contracts(ctx)
        check_primitive_sources(ctx)
        proof = isfile(unit.proof) ? unit.proof : nothing
        local_roots = package_proof_roots(session, unit.package)
        text = proof === nothing ? Base.invokelatest(automatic_proof, unit.name, ctx) : read(proof, String)
        key = verdict_key(unit, program, proof, text, local_roots)
        if cache && cached_verdict(key)
            result.status, result.cached = :verified, true
            return result
        end
        verify_program(unit.name, program, ctx, proof; local_roots = proof === nothing ? nothing : local_roots)
        result.status = :verified
        record_verdict(key)
    catch e
        if e isa Unsupported
            result.message = "compile-error: " * e.msg
        elseif e isa Failure
            result.status = e.kind == "rejected" ? :rejected : :error
            result.message = e.msg
        else
            e isa InterruptException && rethrow()
            result.status = :error
            result.message = "unexpected error, no verdict:\n" * sprint(showerror, e, catch_backtrace())
        end
    end
    return result
end

function dependency_units(result::UnitResult)
    return unique([s.origin.unit for s in result.used if s.origin isa DependencyOrigin])
end

struct Standing
    proved::Bool
    reason::String
end

function standing!(session::Session, results::Dict{String,UnitResult}, standings::Dict{String,Standing},
                   bridges::Dict{Tuple{String,String},Standing}, unit::Unit, active::Vector{String}; cache = true)
    haskey(standings, unit.name) && return standings[unit.name]
    unit.name in active &&
        return Standing(false, "it relies, through other files, on its own contract: " * join([active; unit.name], " -> "))
    result = get!(results, unit.name) do
        println(stderr, "vjl: checking the proof of $(unit.name), whose contracts $(session.root.name) relies on")
        verify_unit(session, unit; cache)
    end
    if result.status !== :verified
        return standings[unit.name] = Standing(false, "the proof of $(package_path(unit.package, unit.file)) does not check")
    end
    push!(active, unit.name)
    for dep in dependency_units(result)
        s = relied_standing!(session, results, standings, bridges, result, dep, active; cache)
        if !s.proved
            pop!(active)
            return standings[unit.name] = Standing(false, "it relies on $(dep.name), which is not proved: $(s.reason)")
        end
    end
    pop!(active)
    return standings[unit.name] = Standing(true, "")
end

function relied_standing!(session, results, standings, bridges, caller::UnitResult, dep::Unit, active; cache = true)
    s = standing!(session, results, standings, bridges, dep, active; cache)
    s.proved || return s
    return bridge!(session, results, bridges, caller, dep; cache)
end

function contract_row(session, spec::LibrarySpec)
    origin = spec.origin
    if origin isa DependencyOrigin
        pkg = origin.unit.package
        place = method_place(pkg, origin.method)
        return (package_signature(origin.signature), pkg.mod === session.root.mod ? place : pkg.name * "/" * place)
    end
    pkg = package_info(session, Base.moduleroot(spec.scope))
    file = string(spec.source.file)
    inside = pkg !== nothing && !startswith(relpath(file, pkg.dir), "..")
    place = inside ? package_path(pkg, file) * ":" * string(spec.source.line) : source_text(spec.source)
    inside && pkg.mod !== session.root.mod && (place = pkg.name * "/" * place)
    return (library_signature(spec), place)
end

function unclaimed_contracts(session::Session, results)
    claimed = Set{Tuple{Module,Int}}()
    for r in values(results)
        r.ctx === nothing || union!(claimed, r.ctx.claimed)
    end
    missing = String[]
    for m in tree(session, session.root.mod), a in contract_annotations(m)
        annotation_key(a) in claimed && continue
        push!(missing, package_path(session.root, string(a.source.file)) * ":" * string(a.source.line))
    end
    return missing
end

function verify_package(dir; cache = true, files = String[], io = stdout)
    check_julia_version()
    pkg = phase(() -> load_package(dir), "loading the package")
    session = Session(pkg)
    units = package_units(session, pkg)
    isempty(units) && throw(Failure("rejected", "$(pkg.name) has no function with a @requires or @ensures"))
    selected = isempty(files) ? units : unique([select_unit(units, pkg.dir, f) for f in files])
    results = Dict{String,UnitResult}()
    for unit in selected
        results[unit.name] = verify_unit(session, unit; cache)
    end
    own = [results[u.name] for u in selected]
    standings = Dict{String,Standing}()
    bridges = Dict{Tuple{String,String},Standing}()
    relied = Dict{Tuple{String,String},Standing}()
    for r in own
        r.status === :verified || continue
        for dep in dependency_units(r)
            relied[(r.unit.name, dep.name)] = relied_standing!(session, results, standings, bridges, r, dep, [r.unit.name]; cache)
        end
    end
    reject_cycles!(pkg, results)
    unclaimed = isempty(files) ? unclaimed_contracts(session, results) : String[]
    isempty(files) && write_receipt(session, own)
    return report_package(io, session, own, results, standings, relied, unclaimed)
end

function reject_cycles!(pkg::PackageInfo, results)
    local_results = [r for r in values(results) if r.unit.package.mod === pkg.mod && r.status === :verified]
    index = Dict(r.unit.name => i for (i, r) in enumerate(local_results))
    edges = Vector{Int}[Int[index[d.name] for d in dependency_units(r) if haskey(index, d.name)] for r in local_results]
    for component in strong_components(edges)
        length(component) > 1 || continue
        files = join(sort!([package_path(pkg, local_results[i].unit.file) for i in component]), ", ")
        for i in component
            local_results[i].status = :rejected
            local_results[i].message = "the files $files rely on each other's contracts, so none of them is proved; " *
                                       "move the functions that call each other into one file"
        end
    end
end

function report_package(io, session, own, results, standings, relied, unclaimed)
    for r in own
        where = isfile(r.unit.proof) ? package_path(r.unit.package, r.unit.proof) : "automatic proof"
        r.cached && (where *= ", cached")
        if r.status === :verified
            for (sig, place) in r.functions
                println(io, "verified: ", sig, "   ", place, " (", where, ")")
            end
        else
            println(io, r.status === :error ? "infrastructure-error: " : "rejected: ",
                    package_path(r.unit.package, r.unit.file), " (", where, "): ", indented(r.message))
        end
    end
    for place in unclaimed
        println(io, "rejected: the contract at $place is on a method that is not claimed: a callable struct, a constructor, a method of another package's function, or a method without concrete argument types")
    end
    proved, assumed, library = Tuple{String,String}[], Tuple{String,String,String}[], Tuple{String,String}[]
    seen = Set{String}()
    for r in own, spec in (r.status === :verified ? r.used : LibrarySpec[])
        row = contract_row(session, spec)
        if spec.origin isa DependencyOrigin
            s = get(relied, (r.unit.name, spec.origin.unit.name), Standing(false, "it was not checked"))
            s.proved ? (row in proved || push!(proved, row)) : push!(assumed, (row..., s.reason))
            push!(seen, first(row))
        elseif !(first(row) in seen)
            push!(seen, first(row))
            push!(library, row)
        end
    end
    unique!(assumed)
    transitive = Tuple{String,String}[]
    for (name, s) in standings
        s.proved || continue
        r = get(results, name, nothing)
        r === nothing && continue
        for spec in r.used
            spec.origin isa DependencyOrigin && continue
            row = contract_row(session, spec)
            first(row) in seen && continue
            push!(seen, first(row))
            push!(transitive, row)
        end
    end
    plural(n, word) = "$n $word$(n == 1 ? "" : "s")"
    if !isempty(proved)
        println(io, "relying on ", plural(length(proved), "contract"), " proved in this run:")
        foreach(l -> println(io, l), assumption_lines(sort!(proved)))
    end
    if !isempty(assumed)
        println(io, "assuming ", plural(length(assumed), "contract"), " of other files or packages that is not proved:")
        for (sig, place, reason) in sort!(assumed)
            println(io, "  ", sig, "   ", place, "\n    ", indented(reason))
        end
    end
    if !isempty(library) || !isempty(transitive)
        all_library = sort!([library; transitive])
        println(io, "assuming ", plural(length(all_library), "library contract"), ":")
        foreach(l -> println(io, l), assumption_lines(all_library))
    end
    nverified = count(r -> r.status === :verified, own)
    ncached = count(r -> r.cached, own)
    summary = "$(session.root.name): $nverified of $(plural(length(own), "file")) with contracts verified"
    ncached > 0 && (summary *= " ($ncached unchanged since a cached verdict)")
    println(io, summary)
    any(r -> r.status === :error, own) && return 2
    return nverified == length(own) && isempty(unclaimed) ? 0 : 1
end
