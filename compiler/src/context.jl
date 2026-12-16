# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const CC = Core.Compiler

unsupported(msg) = throw(Unsupported(msg))

mutable struct CutInfo
    stmt::Int
    pc::Int
    invariant::ProofAnnotation
    decreases::Union{Nothing,ProofAnnotation}
    keep::Vector{Bool}
    phase::Int
    handlers::Vector{Int}
    slots::Dict{Symbol,Int}
end

struct StorageAccess
    kind::Symbol
    element::Type
    argument::Any
    operation::String
    statement::Int
end

mutable struct StorageMethod
    matrix_accesses::Vector{StorageAccess}
    fresh::BitSet
    checked_globals::Int
    writes::Vector{StorageAccess}
    calls::Vector{Tuple{Int,Vector{Any}}}
    returned_by::Dict{Int,Int}
    library_exposes_storage::Bool
end

StorageMethod() = StorageMethod(StorageAccess[], BitSet(), -1, StorageAccess[], [], Dict(), false)

mutable struct FnInfo
    id::Int
    sig::Any
    name::String
    ci::Any
    rettype::Any
    nargs::Int
    nvars::Int
    code::Vector{LocatedInstruction}
    requires::Vector{Any}
    ensures::Vector{Any}
    decreases::Union{Nothing,ProofAnnotation}
    modifies::Vector{Int}
    cuts::Vector{CutInfo}
    callees::Vector{Int}
    assigned::Vector{Int}
    stable_defs::Dict{Int,StableDef}
    loops::Vector{NamedTuple}
    user::Bool
    fresh::Set{Int}
    heads::Vector{NamedTuple}
    inbounds::Bool
    storage::StorageMethod
end

FnInfo(id::Int, @nospecialize(signature), inbounds::Bool) =
    FnInfo(id, signature, "", nothing, Any, 0, 0, LocatedInstruction[], Any[], Any[], nothing, Int[], CutInfo[], Int[], Int[],
           Dict{Int,StableDef}(), NamedTuple[], false, Set{Int}(), NamedTuple[], inbounds, StorageMethod())

hascontract(fn::FnInfo) = !isempty(fn.requires) || !isempty(fn.ensures)

mutable struct Context
    mod::Module
    fns::Vector{FnInfo}
    index::Dict{Any,Int}
    symbols::IdDict{Any,Int}
    tagnames::Vector{String}
    types::Vector{Any}
    failed::Dict{Any,String}
    library::Vector{LibrarySpec}
    globals::Vector{GlobalRef}
    specdefs::Dict{Any,Any}
    specdef_text::Vector{String}
    defined::Vector{Int}
    realize::Vector{String}
    binders::Set{String}
    claimed::Set{Tuple{Module,Int}}
    exceptions::Bool
    selections::Dict{Any,PrimitiveSelection}
    spec_imports::Set{String}
    package::Any
    contracts::IdDict{Module,ModuleContracts}
    instances::Dict{DataType,Method}
end

struct NeedExceptions <: Exception end

const EXCEPTION = Symbol("#exception")

function Context(mod::Module; exceptions::Bool = false, package = nothing)
    contracts = program_contracts(mod, package)
    library, models, instances = program_declarations(mod, package, contracts)
    CURRENT_MODELS[] = models
    for (T, _) in CURRENT_MODELS[]
        T isa DataType && isconcretetype(T) && !(Base.moduleroot(parentmodule(T)) in (Core, Base)) ||
            unsupported("@model $T: only a concrete type defined outside Core and Base can be modelled")
    end
    return Context(mod, FnInfo[], Dict{Any,Int}(), IdDict{Any,Int}(), String[], Any[], Dict{Any,String}(),
                   library, GlobalRef[], Dict{Any,Any}(), String[], Int[], String[], Set{String}(), Set{Tuple{Module,Int}}(), exceptions, Dict{Any,PrimitiveSelection}(), Set{String}(),
                   package, contracts, instances)
end

in_program(ctx::Context, m::Module) = ctx.package === nothing ? m === ctx.mod : within(ctx.mod, m)

function program_contracts(root::Module, package)
    contracts = IdDict{Module,ModuleContracts}()
    if package === nothing
        contracts[root] = read_contracts(root, m -> m === root)
    else
        contracts = package.session.contracts
    end
    return contracts
end

function program_declarations(root::Module, package, contracts)
    package === nothing && return contracts[root].library, contracts[root].models, contracts[root].instances
    return package_declarations(root, package, contracts)
end

function module_specs(ctx::Context, mod::Module)
    found = get(ctx.contracts, mod, nothing)
    found === nothing || return found.specs
    owner = Base.moduleroot(mod)
    return (ctx.contracts[mod] = read_contracts(mod, m -> within(owner, m))).specs
end

function reachable_methods(ctx::Context, root::Int)
    seen, pending = BitSet(), [root]
    while !isempty(pending)
        id = pop!(pending)
        id in seen && continue
        push!(seen, id)
        append!(pending, ctx.fns[id + 1].callees)
    end
    return seen
end

const GLOBAL_TAG = 4

function global_ref!(ctx::Context, g::GlobalRef)
    Base.binding_module(g.mod, g.name) === g.mod ||
        unsupported("the global $(g.name), which $(g.mod) imports from another module")
    isdefined(g.mod, g.name) || unsupported("the global $(g.name), which has no value")
    k = findfirst(==(g), ctx.globals)
    k === nothing || return k - 1
    push!(ctx.globals, g)
    return length(ctx.globals) - 1
end

const FIRST_TAG = 16

reserved_tag(@nospecialize(x)) = x === UnitRange ? 1 : x === Base.OneTo ? 3 : get(EXCEPTION_TAGS, x, nothing)

known_tag(ctx::Context, @nospecialize(x)) = something(reserved_tag(x), get(ctx.symbols, x, nothing), Some(nothing))

function tag!(ctx::Context, @nospecialize(x))
    tag = known_tag(ctx, x)
    tag === nothing || return tag
    push!(ctx.tagnames, repr(x))
    return ctx.symbols[x] = FIRST_TAG + length(ctx.tagnames) - 1
end

function struct_tag!(ctx::Context, T::DataType)
    isconcretetype(T) && !(T in ctx.types) && push!(ctx.types, T)
    return tag!(ctx, struct_key(T))
end

struct_key(T::DataType) = (w = T.name.wrapper; w === UnitRange || w === Base.OneTo ? w : T)

representable(@nospecialize(x)) =
    x === nothing || x isa Bool || isfixed(typeof(x)) || x isa Float64 || x isa String ||
    x isa Symbol || x isa Type || x isa Enum ||
    x isa Module || x isa UndefInitializer || Base.issingletontype(typeof(x)) ||
    (x isa Tuple && all(representable, x)) ||
    (plain_struct(typeof(x)) && !ismutabletype(typeof(x)) &&
     all(i -> representable(getfield(x, i)), 1:fieldcount(typeof(x)))) ||
    (exception_struct(typeof(x)) && all(i -> !isdefined(x, i) || representable(getfield(x, i)), 1:fieldcount(typeof(x))))

leanint(x::Integer) = x < 0 ? "($x)" : string(x)
float_bits(x::Float64) = "0x" * string(reinterpret(UInt64, x); base = 16, pad = 16)

function float_literal(x::Float64)
    bits = reinterpret(UInt64, x)
    bits == 0x0000000000000000 && return "(Vjl.Binary64.zero false)"
    bits == 0x8000000000000000 && return "(Vjl.Binary64.zero true)"
    bits == 0x7ff0000000000000 && return "(Vjl.Binary64.infinity false)"
    bits == 0xfff0000000000000 && return "(Vjl.Binary64.infinity true)"
    bits == 0x7ff8000000000000 && return "Vjl.Binary64.nan"
    return "(Vjl.Binary64.ofBits $(float_bits(x)))"
end

lean_bytes(x::String) = "([" * join((string(Int(b)) for b in codeunits(x)), ", ") * "] : Vjl.Str)"

within(mod::Module, m::Module) = m === mod || (parentmodule(m) !== m && within(mod, parentmodule(m)))

function literal(ctx::Context, @nospecialize(x))
    x === ctx.mod && unsupported("the program's own module as a value: it is another module when the program runs")
    T = typeof(x)
    (x === nothing || x isa Union{Bool,Float64,String} || isfixed(T)) && return Literal(x)
    x isa Tuple && return Literal(map(y -> literal(ctx, y), x))
    if !(x isa Type) && exception_struct(T)
        fields = Tuple(isdefined(x, i) ? literal(ctx, getfield(x, i)) : UNDEFINED for i in 1:fieldcount(T))
        return Literal(StructValue(struct_tag!(ctx, T), fields))
    end
    if !(x isa Type) && plain_struct(T) && !ismutabletype(T) && !Base.issingletontype(T)
        fields = Tuple(literal(ctx, getfield(x, i)) for i in 1:fieldcount(T))
        return Literal(StructValue(struct_tag!(ctx, T), fields))
    end
    return Literal(SymbolValue(tag!(ctx, x)))
end

function function_id!(ctx::Context, @nospecialize(signature); inbounds::Bool = false)
    id = callee_id!(ctx, signature; inbounds)
    check_matrix_storage(ctx, id)
    return id
end

function callee_id!(ctx::Context, @nospecialize(signature); inbounds::Bool = false)
    sig = inbounds ? (signature, :inbounds) : signature
    haskey(ctx.index, sig) && return ctx.index[sig]
    haskey(ctx.failed, sig) && unsupported(ctx.failed[sig])
    id = length(ctx.fns)
    fn = FnInfo(id, signature, inbounds)
    push!(ctx.fns, fn)
    ctx.index[sig] = id
    try
        compile_function!(ctx, fn)
    catch e
        e isa Unsupported || rethrow()

        msg = startswith(e.msg, "in ") ? e.msg : "in $(sig_string(signature)): $(e.msg)"
        ctx.failed[sig] = msg
        delete!(ctx.index, sig)
        empty!(fn.code)
        push!(fn.code, LocatedInstruction(Fail(), nothing))
        empty!(fn.cuts)
        empty!(fn.requires)
        empty!(fn.ensures)
        empty!(fn.callees)
        unsupported(msg)
    end
    return id
end

sig_string(sig) = string(sig.parameters[1] <: Function && Base.issingletontype(sig.parameters[1]) ?
                         sig.parameters[1].instance : sig.parameters[1],
                         "(", join(("::$T" for T in sig.parameters[2:end]), ", "), ")")

singleton_type(@nospecialize(x)) = x isa Type ? Type{x} : typeof(x)

function marker_kind(code, @nospecialize(st))
    st isa Expr && st.head === :call || return nothing
    f = st.args[1]
    f isa Core.SSAValue && (f = code[f.id])
    f isa GlobalRef && f.mod === VJLContracts && f.name in (:requires, :ensures, :invariant, :decreases, :modifies) || return nothing
    return f.name
end
