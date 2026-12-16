# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function compile_function!(ctx::Context, fn::FnInfo)
    lw = Lowering(ctx, fn)
    analyse!(lw)
    prepare!(lw)
    lower!(lw)
    layout!(lw)
    union!(ctx.claimed, lw.claims)
    return fn
end

function unassigned_field(@nospecialize(T), seen = Any[])
    T isa DataType && !(T in seen) && modelled(T) === nothing || return nothing
    push!(seen, T)
    (T <: Vector || matrix_type(T)) && return unassigned_field(eltype(T), seen)
    isstructtype(T) && isconcretetype(T) && T !== BigInt && T !== String || return nothing
    T <: Tuple || T.name.n_uninitialized == 0 || return T
    for F in fieldtypes(T)
        U = unassigned_field(F, seen)
        U === nothing || return U
    end
    return nothing
end

function owned(mod::Module, @nospecialize(T), depth = 0)
    depth > 30 && return false
    T isa TypeVar && return owned(mod, T.ub, depth + 1)
    T isa UnionAll && return owned(mod, T.body, depth + 1)
    T isa Union && return owned(mod, T.a, depth + 1) && owned(mod, T.b, depth + 1)
    T isa Core.TypeofVararg && return isdefined(T, :T) && owned(mod, T.T, depth + 1)
    T isa DataType || return false
    within(mod, T.name.module) && return true
    return any(P -> owned(mod, P, depth + 1), T.parameters)
end

function foreign_methods(mod::Module)
    found = Method[]
    Base.visit(Core.methodtable) do m
        within(mod, m.module) && !owned(mod, m.sig) && push!(found, m)
    end
    return found
end

function contracted_library_method(mod::Module, spec::LibrarySpec)
    isempty(spec.keywords) || return nothing
    target = spec.self === nothing ? Core.Typeof(spec.callee) : spec.self
    m = try
        which(Tuple{target, spec.types...})
    catch
        return nothing
    end
    within(mod, m.module) || return nothing
    src = Base.uncompressed_ast(m)
    return any(st -> marker_kind(src.code, st) in (:requires, :ensures), src.code) ? m : nothing
end

function compile_module(mod::Module; package = nothing)
    for m in foreign_methods(mod)
        unsupported("the program adds the method $(m.sig) to a function of another module for types it does not define, which changes that function for all code")
    end
    try
        return compile_module(mod, false, package)
    catch e
        e isa NeedExceptions || rethrow()
    end
    exception_cell!(mod)
    return Base.invokelatest(compile_module, mod, true, package)
end

function check_library_methods(ctx::Context, specs)
    for spec in specs
        m = contracted_library_method(ctx.mod, spec)
        m === nothing ||
            unsupported("@library $(m.name): the method has its own @requires or @ensures; a method can have a Julia contract or a @library contract, not both")
    end
end

const EXCEPTION_CELLS = WeakKeyDict{Module,Nothing}()

function exception_cell!(mod::Module)
    get!(EXCEPTION_CELLS, mod) do
        isdefined(mod, EXCEPTION) && unsupported("the program defines `$EXCEPTION`, which the compiler needs for exception state")
        Core.eval(mod, Expr(:global, Expr(:(=), Expr(:(::), EXCEPTION, :Any), nothing)))
        nothing
    end
end

is_exception_cell(ctx, g) = ctx.exceptions && g.mod === ctx.mod && g.name === EXCEPTION && haskey(EXCEPTION_CELLS, g.mod)

function leading_markers(src)
    body = false
    for st in src.code
        kind = marker_kind(src.code, st)
        if kind in (:requires, :ensures, :modifies)
            body && return false
        elseif !(kind === :decreases || st isa GlobalRef || st isa Core.NewvarNode ||
                 Meta.isexpr(st, :(=)) && (st.args[2] isa Core.SlotNumber && st.args[2].id <= src.nargs ||
                                           st.args[2] == Expr(:call, GlobalRef(Core, :Box))))
            body = true
        end
    end
    return true
end

function module_methods(mod)
    methods_found = Method[]
    for name in names(mod; all = true)
        isdefined(mod, name) || continue
        f = getglobal(mod, name)
        f isa Function && parentmodule(f) === mod || continue
        for m in methods(f)
            parentmodule(m) === mod && push!(methods_found, m)
        end
    end
    return sort!(unique!(methods_found); by = m -> (m.line, string(m.name)))
end

has_contract(m::Method) = (src = Base.uncompressed_ast(m); any(st -> marker_kind(src.code, st) in (:requires, :ensures), src.code))

function contract_entries(mod, instances, methods_found = module_methods(mod))
    entries = DataType[]
    for (sig, method) in instances
        has_contract(method) ||
            unsupported("@instance: $(sig_string(sig)) must select the same method with a Julia contract")
    end
    for m in methods_found
        src = Base.uncompressed_ast(m)
        if !any(st -> marker_kind(src.code, st) in (:requires, :ensures), src.code)
            any(st -> marker_kind(src.code, st) === :modifies, src.code) &&
                unsupported("$(m.name): @modifies without @requires or @ensures is not a contract, so nothing checks it; add @ensures true")
            continue
        end
        startswith(string(m.name), '#') &&
            unsupported("a contract in $(m.name), which Julia generates for a function with keyword arguments or a closure")
        leading_markers(src) ||
            unsupported("$(m.name): @requires, @ensures and @modifies must be the first statements of the function body")
        sig = m.sig
        if sig isa DataType && all(concrete_argument, sig.parameters[2:end])
            push!(entries, sig)
        else
            selected = sort!([s for (s, method) in instances if method === m]; by = string)
            isempty(selected) && unsupported("$(m.name): declare concrete calls to this method with @instance")
            append!(entries, selected)
        end
    end
    for (sig, method) in instances
        sig in entries && instance_method(sig) === method ||
            unsupported("@instance: $(sig_string(sig)) must select the same method with a Julia contract")
    end
    return entries
end

function compile_module(mod::Module, exceptions::Bool, package = nothing)
    ctx = Context(mod; exceptions, package)
    check_library_methods(ctx, package === nothing ? ctx.library : package_library_pool(package))
    for sig in (package === nothing ? contract_entries(mod, ctx.instances) : package_entries(ctx, package))
        for T in sig.parameters[2:end]
            U = unassigned_field(T)
            U === nothing ||
                unsupported("$(which(sig).name): a parameter of type $T can hold a $U with unassigned fields, which no claim covers")
        end
        function_id!(ctx, sig)
    end
    any(hascontract, ctx.fns) || unsupported("no function has a @requires or @ensures")
    package === nothing || check_dependency_globals(ctx)
    for fn in ctx.fns
        if hascontract(fn)
            check_matrix_storage(ctx, fn.id)
            check_array_storage(ctx, fn)
        end
    end
    name_functions!(ctx)
    return ctx
end

const LEAN_KEYWORDS = Set(split("""
    True False fun let in at from have show end do then else if match with theorem def by open import
    where Type Prop Sort for instance class structure inductive namespace section variable
    universe at using calc mut return unless try catch finally nomatch nofun this
    sorry forall exists axiom private deriving"""))

function lean_ident(name::AbstractString)
    occursin(r"^[A-Za-z_][A-Za-z0-9_]*!*$", name) || return nothing
    name in LEAN_KEYWORDS && return name * "_"
    name == "_" && return nothing
    return String(name)
end

function proof_type_name(ctx, @nospecialize(T))
    T === Union{} && return "bottom"
    if T isa DataType && (T <: Function && Base.issingletontype(T) || T <: Type)
        if T <: Type && length(T.parameters) == 1 && T.parameters[1] isa DataType
            return "type_" * proof_type_name(ctx, T.parameters[1])
        elseif T <: Function && Base.issingletontype(T)
            mod = parentmodule(T.instance)
            prefix = within(ctx.mod, mod) ? submodule_prefix(ctx, mod) : join(fullname(mod), "_") * "_"
            return prefix * replace(spec_component(nameof(T.instance)), "!" => "_bang")
        end
    end
    if T isa DataType && T <: Vector
        return "vec_" * proof_type_name(ctx, eltype(T))
    elseif T isa DataType && T <: Tuple
        return "tuple$(length(T.parameters))_" * join(map(P -> proof_type_name(ctx, P), T.parameters), "_")
    end
    short = spec_argument_name(T)
    if T isa DataType && startswith(short, "type_")
        mod = T.name.module
        prefix = mod === ctx.mod ? "" : join(fullname(mod), "_") * "_"
        suffix = join(("_" * (P isa Type ? proof_type_name(ctx, P) : spec_component(P)) for P in T.parameters))
        return prefix * spec_component(T.name.name) * suffix
    end
    return short
end

submodule_prefix(ctx::Context, mod::Module) =
    ctx.package === nothing || mod === ctx.mod ? "" : join(fullname(mod)[length(fullname(ctx.mod))+1:end], "_") * "_"

function name_functions!(ctx::Context)
    taken = Set{String}()
    instances = keys(ctx.instances)
    for fn in ctx.fns
        signature = fn.sig.parameters
        T = first(signature)
        callable = T <: Function && Base.issingletontype(T)
        method = which(fn.sig)
        raw = callable ? string(nameof(T.instance)) : "call"
        base = occursin("__", raw) ? "encoded_" * bytes2hex(codeunits(raw)) : spec_component(raw)
        own = callable && in_program(ctx, parentmodule(T.instance))
        own && (base = submodule_prefix(ctx, parentmodule(T.instance)) * base)
        named_instance = fn.sig in instances && count(s -> first(s.parameters) === T, instances) == 1
        unambiguous = own && (named_instance || length(methods(T.instance)) == 1 && method.sig == fn.sig)
        qualifier = if unambiguous
            ""
        else
            owner = own ? "" : callable ? join(fullname(parentmodule(T.instance)), "_") * "__" : proof_type_name(ctx, T) * "__"
            args = isempty(signature[2:end]) ? "noargs" : join(map(P -> proof_type_name(ctx, P), signature[2:end]), "__")
            "__" * owner * args
        end
        fn.inbounds && (qualifier *= "__inbounds")
        name = replace(base, r"!*\z" => ending -> qualifier * ending; count = 1)
        name in taken && unsupported("the methods for $(sig_string(fn.sig)) have the same proof name $name")
        push!(taken, name)
        fn.name = name
    end
    for k in 0:length(ctx.library)-1
        name = library_proof_name(ctx, k)
        name in taken && unsupported("the @library contract of $(library_signature(ctx.library[k + 1])) has the proof name $name, which is taken")
        push!(taken, name)
    end
end

library_part(x) = (s = replace(string(x), "!" => "_bang"); occursin(r"^[A-Za-z0-9_]+$", s) ? s : "encoded_" * bytes2hex(codeunits(s)))

function library_type_part(@nospecialize(T), qualified::Bool)
    scalar = scalar_type(T)
    scalar === nothing || return scalar.name
    T === VjlReal && return "real"
    T isa DataType && T <: Vector && return "vec_" * library_type_part(eltype(T), qualified)
    T isa DataType && T <: Tuple && !(T <: NamedTuple) &&
        return "tuple$(length(T.parameters))_" * join((library_type_part(P, qualified) for P in T.parameters), "_")
    T isa DataType || return "type_" * bytes2hex(codeunits(string(T)))
    prefix = qualified ? join(map(library_part, fullname(T.name.module)), "_") * "_" : ""
    parts = [P isa Type ? library_type_part(P, qualified) : library_part(P) for P in T.parameters]
    return prefix * join([library_part(nameof(T)); parts], "_")
end

const OPERATOR_WORDS = Dict("+" => "op_add", "-" => "op_sub", "*" => "op_mul", "/" => "op_div", "^" => "op_pow",
                            "//" => "op_rational", "\\" => "op_ldiv", "==" => "op_eq", "!=" => "op_ne", "<" => "op_lt",
                            "<=" => "op_le", ">" => "op_gt", ">=" => "op_ge", "&" => "op_and", "|" => "op_or",
                            "<<" => "op_shl", ">>" => "op_shr", ">>>" => "op_ushr", "!" => "op_not", "~" => "op_bitnot")

function library_callee_part(ctx::Context, @nospecialize(f), arity::Int, qualified::Bool)
    f isa Function && Base.issingletontype(typeof(f)) || return library_type_part(f, qualified)
    raw = string(nameof(f))
    name = raw == "-" && arity == 1 ? "op_neg" : get(() -> library_part(raw), OPERATOR_WORDS, raw)
    mod = parentmodule(f)
    within(ctx.mod, mod) && return submodule_prefix(ctx, mod) * name
    mod in (Main, Base, Core) && return name
    return join(map(library_part, fullname(mod)), "_") * "_" * name
end

function library_base(ctx::Context, spec::LibrarySpec, qualified::Bool)
    n = length(spec.types) - length(spec.keywords)
    callee = spec.self === nothing ? library_callee_part(ctx, spec.callee, n, qualified) :
             "call__" * library_type_part(spec.self, qualified)
    args = n == 0 ? "noargs" : join((library_type_part(T, qualified) for T in spec.types[1:n]), "__")
    keywords = join(("__kw_" * library_part(kw) * "_" * library_type_part(T, qualified)
                     for (kw, T) in zip(spec.keywords, spec.types[n+1:end])))
    return "lib_" * callee * "__" * args * keywords
end

function library_proof_name(ctx::Context, k::Int)
    spec = ctx.library[k + 1]
    plain = library_base(ctx, spec, false)
    count(s -> library_base(ctx, s, false) == plain, ctx.library) == 1 && return plain
    return library_base(ctx, spec, true)
end
