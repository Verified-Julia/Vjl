# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct PackageInfo
    name::String
    uuid::Base.UUID
    dir::String
    mod::Module
end

struct Unit
    package::PackageInfo
    file::String
    name::String
    proof::String
    methods::Vector{Method}
end

struct DependencyOrigin
    unit::Unit
    method::Method
    signature::DataType
    statics::Dict{Symbol,Any}
end

mutable struct Session
    root::PackageInfo
    packages::IdDict{Module,Union{Nothing,PackageInfo}}
    trees::IdDict{Module,Vector{Module}}
    units::IdDict{Module,Union{Vector{Unit},String}}
    entries::IdDict{Module,Dict{DataType,Tuple{Unit,Method}}}
    dependencies::Dict{Tuple{String,DataType},LibrarySpec}
    contract_modules::Vector{Tuple{Module,Module}}
    contracts::IdDict{Module,ModuleContracts}
    pool::Vector{LibrarySpec}
    models::Vector{Tuple{Any,Any}}
end

struct PackageScope
    session::Session
    unit::Unit
end

function project_info(dir::AbstractString)
    path = joinpath(dir, "Project.toml")
    isfile(path) || throw(Failure("infrastructure-error", "$dir has no Project.toml"))
    toml = Base.parsed_toml(path)
    name, uuid = get(toml, "name", nothing), get(toml, "uuid", nothing)
    name isa String && uuid isa String ||
        throw(Failure("infrastructure-error", "$path does not declare a package name and uuid"))
    return name, Base.UUID(uuid)
end

function load_package(dir::AbstractString)
    isdir(dir) || throw(Failure("infrastructure-error", "$dir is not a directory"))
    dir = realpath(dir)
    name, uuid = project_info(dir)
    mod = try
        Base.require(Base.PkgId(uuid, name))
    catch e
        cause = e
        while cause isa LoadError
            cause = cause.error
        end
        cause isa InterruptException && rethrow()
        throw(Failure("rejected", "the package $name raised an error while loading:\n" * sprint(showerror, cause)))
    end
    return PackageInfo(name, uuid, dir, mod)
end

function module_tree(root::Module)
    found = Module[root]
    k = 1
    while k <= length(found)
        m = found[k]
        for n in sort!(names(m; all = true))
            Base.invokelatest(isdefinedglobal, m, n) || continue
            v = Base.invokelatest(getglobal, m, n)
            v isa Module && v !== m && parentmodule(v) === m && !(v in found) && push!(found, v)
        end
        k += 1
    end
    return found
end

tree(session::Session, root::Module) = get!(() -> module_tree(root), session.trees, root)

function package_info(session::Session, root::Module)
    get!(session.packages, root) do
        root === session.root.mod && return session.root
        dir = pkgdir(root)
        dir === nothing && return nothing
        isfile(joinpath(dir, "Project.toml")) || return nothing
        id = Base.PkgId(root)
        id.uuid === nothing && return nothing
        return PackageInfo(id.name, id.uuid, realpath(dir), root)
    end
end

function contract_packages(root::PackageInfo)
    found = Module[]
    for (id, m) in Base.loaded_modules
        m === root.mod && continue
        id.name in ("VJL", "VJLContracts") && continue
        any(x -> module_registry(x) !== nothing, module_tree(m)) && push!(found, m)
    end
    return sort!(found; by = m -> string(nameof(m)))
end

function Session(root::PackageInfo)
    session = Session(root, IdDict{Module,Union{Nothing,PackageInfo}}(), IdDict{Module,Vector{Module}}(),
                      IdDict{Module,Union{Vector{Unit},String}}(), IdDict{Module,Dict{DataType,Tuple{Unit,Method}}}(),
                      Dict{Tuple{String,DataType},LibrarySpec}(), Tuple{Module,Module}[], IdDict{Module,ModuleContracts}(),
                      LibrarySpec[], Tuple{Any,Any}[])
    session.packages[root.mod] = root
    for owner in [root.mod; contract_packages(root)]
        for m in tree(session, owner)
            push!(session.contract_modules, (m, owner))
        end
    end
    for (m, owner) in session.contract_modules
        found = try
            Base.invokelatest(read_contracts, m, x -> within(owner, x))
        catch e
            e isa Unsupported || rethrow()
            owner === root.mod && rethrow()
            continue
        end
        session.contracts[m] = found
        append!(session.pool, found.library)
        for (T, S) in found.models
            k = findfirst(p -> p[1] === T, session.models)
            k === nothing && (push!(session.models, (T, S)); continue)
            session.models[k][2] === S || unsupported("two @model declarations for $T, as $(session.models[k][2]) and $S")
        end
    end
    return session
end


function package_declarations(root::Module, scope::PackageScope, contracts)
    instances = Dict{DataType,Method}()
    for m in tree(scope.session, root)
        haskey(contracts, m) && merge!(instances, contracts[m].instances)
    end
    return LibrarySpec[], scope.session.models, instances
end

package_library_pool(scope::PackageScope) = scope.session.pool

library_candidates(ctx::Context) = ctx.package === nothing ? ctx.library : ctx.package.session.pool

function library_slot!(ctx::Context, spec::LibrarySpec)
    k = findfirst(s -> s === spec, ctx.library)
    k === nothing || return k - 1
    ctx.package === nothing && error("a library contract outside the program's list")
    push!(ctx.library, spec)
    return length(ctx.library) - 1
end

function package_methods(session::Session, root::Module)
    found = Method[]
    for mod in tree(session, root)
        for name in names(mod; all = true)
            Base.invokelatest(isdefinedglobal, mod, name) || continue
            f = Base.invokelatest(getglobal, mod, name)
            f isa Function && parentmodule(f) === mod || continue
            for m in methods(f)
                within(root, m.module) && push!(found, m)
            end
        end
    end
    return sort!(unique!(found); by = m -> (string(m.file), m.line, string(m.name)))
end

source_file(m::Method) = (f = string(m.file); isfile(f) ? realpath(f) : f)

function unit_name(pkg::PackageInfo, file::AbstractString)
    rel = relpath(file, joinpath(pkg.dir, "src"))
    parts = splitpath(rel)
    (first(parts) == ".." || !endswith(rel, ".jl")) &&
        unsupported("$file has a contract but is not a .jl file under $(joinpath(pkg.dir, "src"))")
    parts[end] = parts[end][1:end-3]
    components = parts == [pkg.name] ? [pkg.name] : [pkg.name; parts]
    for c in components
        lean_ident(c) == c ||
            unsupported("src/$rel has a contract, but `$c` is not a Lean identifier, so it cannot name the proof module")
    end
    return join(components, "."), joinpath(pkg.dir, "vjl", parts...) * ".lean"
end

function package_units(session::Session, pkg::PackageInfo)
    cached = get(session.units, pkg.mod, nothing)
    cached isa Vector{Unit} && return cached
    cached isa String && unsupported(cached)
    try
        files = Dict{String,Vector{Method}}()
        for m in package_methods(session, pkg.mod)
            has_contract(m) && push!(get!(Vector{Method}, files, source_file(m)), m)
        end
        units = Unit[]
        for file in sort!(collect(keys(files)))
            name, proof = unit_name(pkg, file)
            push!(units, Unit(pkg, file, name, proof, sort!(files[file]; by = m -> (m.line, string(m.name)))))
        end
        return session.units[pkg.mod] = units
    catch e
        e isa Unsupported || rethrow()
        session.units[pkg.mod] = e.msg
        rethrow()
    end
end

function unit_entries(session::Session, unit::Unit, instances::Dict{DataType,Method})
    own = Dict(sig => m for (sig, m) in instances if m in unit.methods)
    return contract_entries(unit.package.mod, own, unit.methods)
end

package_entries(ctx::Context, scope::PackageScope) = unit_entries(scope.session, scope.unit, ctx.instances)

function package_instances(session::Session, pkg::PackageInfo)
    instances = Dict{DataType,Method}()
    for m in tree(session, pkg.mod)
        merge!(instances, Base.invokelatest(read_contracts, m, x -> within(pkg.mod, x)).instances)
    end
    return instances
end

function entry_table(session::Session, root::Module)
    get!(session.entries, root) do
        table = Dict{DataType,Tuple{Unit,Method}}()
        pkg = package_info(session, root)
        pkg === nothing && return table
        units = try
            package_units(session, pkg)
        catch e
            e isa Unsupported || rethrow()
            return table
        end
        instances = try
            package_instances(session, pkg)
        catch e
            e isa Unsupported || rethrow()
            return table
        end
        for unit in units
            sigs = try
                Base.invokelatest(unit_entries, session, unit, instances)
            catch e
                e isa Unsupported || rethrow()
                continue
            end
            foreach(sig -> table[sig] = (unit, which(sig)), sigs)
        end
        table
    end
end

function annotation_markers(m::Method)
    src = Base.uncompressed_ast(m)
    requires, ensures, modifies = Any[], Any[], String[]
    names = Base.method_argnames(m)
    for st in src.code
        kind = marker_kind(src.code, st)
        if kind === :requires || kind === :ensures
            push!(kind === :requires ? requires : ensures, marker_annotation(st.args[2]).expression)
        elseif kind === :modifies
            for a in st.args[2:end]
                a isa Core.SlotNumber && 2 <= a.id <= length(names) || return nothing
                push!(modifies, string(names[a.id]))
            end
        end
    end
    return requires, ensures, modifies, [string(n) for n in names[2:end]]
end

function dependency_contract(ctx::Context, callee, ats)
    ctx.package === nothing && return nothing
    callee.c === nothing && return nothing
    f = something(callee.c)
    f isa Function && Base.issingletontype(typeof(f)) || return nothing
    all(T -> T isa Type && concrete_argument(T), ats) || return nothing
    sig = Tuple{typeof(f), ats...}
    scope = ctx.package
    session = scope.session
    entry = get(entry_table(session, Base.moduleroot(parentmodule(f))), sig, nothing)
    entry === nothing && return nothing
    unit, method = entry
    unit.file == scope.unit.file && unit.package.mod === scope.unit.package.mod && return nothing
    return get!(session.dependencies, (unit.name, sig)) do
        markers = annotation_markers(method)
        markers === nothing && unsupported("the contract of $(sig_string(sig)) modifies something other than a parameter")
        requires, ensures, modifies, names = markers
        length(names) == length(ats) || unsupported("the contract of $(sig_string(sig)) has varargs")
        typed = Base.code_typed_by_type(sig; optimize = false)
        length(typed) == 1 || unsupported("no unique typed code for $(sig_string(sig))")
        code, result = only(typed)
        statics = static_parameters(method, code.parent, sig)
        LibrarySpec(f, nothing, names, Any[ats...], Symbol[], result, map(strip_lines, requires), map(strip_lines, ensures),
                    modifies, true, method.module, LineNumberNode(Int(method.line), method.file),
                    DependencyOrigin(unit, method, sig, statics))
    end
end

library_statics(spec::LibrarySpec) = spec.origin isa DependencyOrigin ? spec.origin.statics : Dict{Symbol,Any}()

claims_realizable(spec::LibrarySpec) = !(spec.origin isa DependencyOrigin)

dependency_specs(ctx::Context) = [s for s in ctx.library if s.origin isa DependencyOrigin]

function check_dependency_globals(ctx::Context)
    deps = dependency_specs(ctx)
    isempty(deps) && return
    for g in ctx.globals
        is_exception_cell(ctx, g) && continue
        isconst(g.mod, g.name) && continue
        unsupported("the program reads the global $(g.mod).$(g.name), which $(library_signature(first(deps))) may change: " *
                    "a function verified in another file or package may assign globals, so a caller relying on its contract can read only constant globals")
    end
end
