# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJLContracts: VJLContracts, Annotation, Registry, Declaration, Unsupported, VjlReal, closedinterval, Spec
using VJLContracts: @requires, @ensures, @invariant, @decreases, @modifies, @spec, @library, @model, @instance

const ProofAnnotation = Annotation

type_argument(T) = T isa DataType && T <: Type && length(T.parameters) == 1 &&
    T.parameters[1] isa Type && !Base.has_free_typevars(T)
concrete_argument(T) = T isa DataType && (isconcretetype(T) || type_argument(T))

function instance_method(sig)
    return try
        which(sig)
    catch
        unsupported("@instance: no unique Julia method for $(sig_string(sig))")
    end
end

function instance_signature(program, mod, f, types)
    f isa Function && program(parentmodule(f)) ||
        unsupported("@instance needs a function defined in the program")
    all(concrete_argument, types) || unsupported("@instance needs concrete argument types")
    sig = Tuple{typeof(f), types...}
    method = instance_method(sig)
    program(method.module) || unsupported("@instance: $(sig_string(sig)) selects a method outside the program")
    return sig, method
end

struct SpecFun
    mod::Module
    name::Symbol
    params::Vector{Tuple{Symbol,Any}}
    body::Any
    decreases::Any
    method::Method
    domain::Any
end

function tail_value(ex)
    ex isa Expr || return ex
    if ex.head === :return && length(ex.args) == 1
        return tail_value(only(ex.args))
    elseif ex.head in (:if, :elseif)
        return Expr(ex.head, ex.args[1], (tail_value(a) for a in ex.args[2:end])...)
    elseif ex.head === :block
        last_stmt = findlast(a -> !(a isa LineNumberNode), ex.args)
        isnothing(last_stmt) && return ex
        args = copy(ex.args)
        args[last_stmt] = tail_value(args[last_stmt])
        return Expr(:block, args...)
    end
    return ex
end

function spec_body(body)
    measure = nothing
    stmts = body isa Expr && body.head === :block ? body.args : Any[body]
    kept = Any[]
    for st in stmts
        if st isa Expr && st.head === :macrocall && st.args[1] === Symbol("@decreases")
            rest = filter(a -> !(a isa LineNumberNode), st.args[2:end])
            measure = length(rest) == 1 ? rest[1] : Expr(:tuple, rest...)
        elseif !(st isa LineNumberNode)
            push!(kept, st)
        end
    end
    return tail_value(length(kept) == 1 ? only(kept) : Expr(:block, kept...)), measure
end

function spec_function(mod, d)
    sig = Tuple{typeof(d.f), d.types...}
    method = d.method
    method.sig == sig && method.module === mod || unsupported("@spec: cannot identify the declared method of $(d.name)")
    body, measure = spec_body(d.body)
    return SpecFun(mod, d.name, collect(Tuple{Symbol,Any}, zip(d.names, d.types)), body, measure, method, d.domain)
end

struct LibrarySpec
    callee::Any
    self::Any
    names::Vector{String}
    types::Vector{Any}
    keywords::Vector{Symbol}
    result::Any
    requires::Vector{Any}
    ensures::Vector{Any}
    modifies::Vector{String}
    impure::Bool
    scope::Module
    source::LineNumberNode
    origin::Any
end

strip_lines(ex) = ex isa Expr ? Expr(ex.head, (strip_lines(a) for a in ex.args if !(a isa LineNumberNode))...) : ex

function library_clauses(body)
    requires, ensures, modifies, impure = Any[], Any[], String[], false
    for st in (body isa Expr && body.head === :block ? body.args : Any[body])
        st isa LineNumberNode && continue
        st isa Expr && st.head === :macrocall ||
            unsupported("@library: only @requires, @ensures, @modifies and @impure may appear in the body")
        name = st.args[1]
        rest = filter(a -> !(a isa LineNumberNode), st.args[2:end])
        if name in (Symbol("@requires"), Symbol("@ensures"))
            length(rest) == 1 || unsupported("@library: $name takes one expression")
            push!(name === Symbol("@requires") ? requires : ensures, only(rest))
        elseif name === Symbol("@modifies")
            all(a -> a isa Symbol, rest) || unsupported("@library: @modifies takes parameter names")
            append!(modifies, string.(rest))
        elseif name === Symbol("@impure")
            isempty(rest) && !impure || unsupported("@library: @impure takes no arguments and appears once")
            impure = true
        else
            unsupported("@library: only @requires, @ensures, @modifies and @impure may appear in the body")
        end
    end
    return requires, ensures, modifies, impure
end

function library_spec(mod, source, d)
    requires, ensures, modifies, impure = library_clauses(d.body)
    return LibrarySpec(d.callee, d.self, d.names, d.types, d.keywords, d.result, map(strip_lines, requires),
                       map(strip_lines, ensures), modifies, impure, mod, source, nothing)
end

struct ModuleContracts
    specs::Vector{SpecFun}
    library::Vector{LibrarySpec}
    models::Vector{Tuple{Any,Any}}
    instances::Dict{DataType,Method}
end

ModuleContracts() = ModuleContracts(SpecFun[], LibrarySpec[], Tuple{Any,Any}[], Dict{DataType,Method}())

function module_registry(mod::Module)
    Base.invokelatest(isdefinedglobal, mod, VJLContracts.REGISTRY) || return nothing
    r = Base.invokelatest(getglobal, mod, VJLContracts.REGISTRY)
    return r isa Registry ? r : nothing
end

function read_contracts(mod::Module, program)
    found = ModuleContracts()
    r = module_registry(mod)
    r === nothing && return found
    for d in r.declarations
        if d.kind === :malformed
            unsupported(d.data.message)
        elseif d.kind === :instance
            sig, method = instance_signature(program, mod, d.data.f, d.data.types)
            found.instances[sig] = method
        elseif d.kind === :spec
            push!(found.specs, spec_function(mod, d.data))
        elseif d.kind === :library
            push!(found.library, library_spec(mod, d.source, d.data))
        elseif d.kind === :model
            push!(found.models, (d.data.T, d.data.S))
        end
    end
    return found
end

function contract_annotations(mod::Module)
    r = module_registry(mod)
    r === nothing && return Annotation[]
    return [a for a in r.annotations if a.kind in (:requires, :ensures)]
end

annotation_key(a::Annotation) = (a.mod, a.index)

function marker_annotation(@nospecialize(x))
    x isa QuoteNode && (x = x.value)
    x isa Annotation || unsupported("a contract marker without its annotation")
    return x
end
