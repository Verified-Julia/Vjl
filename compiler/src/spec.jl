# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

both(xs...) = (ys = filter(!=("True"), collect(xs)); isempty(ys) ? "True" : join(map(paren, ys), " ∧ "))
implies(p, q) = q == "True" ? "True" : "$(paren(p)) → $(paren(q))"

mutable struct SpecEnv
    ctx::Any
    scope::Module
    vars::Dict{Symbol,Term}
    olds::Dict{Symbol,Term}
    statics::Dict{Symbol,Any}
    exact::Bool
    binders::Vector{ContractBinder}
    stack::Vector{Any}
    self::Any
    locals::Set{Symbol}
    deep::Set{String}
    reassigned::Dict{Symbol,Term}
    unreadable::Dict{Symbol,Any}
    typed::Dict{String,Any}
    used::Set{String}
    facts::Vector{Fact}
    recursion::Any
    plain::Bool
end

SpecEnv(ctx; scope = ctx.mod, exact = false, statics = Dict{Symbol,Any}()) =
    SpecEnv(ctx, scope, Dict{Symbol,Term}(), Dict{Symbol,Term}(), statics, exact, ContractBinder[], Any[], nothing, Set{Symbol}(), Set{String}(), Dict{Symbol,Term}(), Dict{Symbol,Any}(),
            Dict{String,Any}(), Set{String}(), Fact[], nothing, false)

typing_record(@nospecialize(T)) =
    T isa DataType && isconcretetype(T) && ((T <: Tuple && !Base.isvatuple(T)) || plain_struct(T))

function typable(@nospecialize(T), depth = 0)
    isfixed(T) && return true
    depth > 4 && return false
    T isa DataType && T <: Vector && return typable(contract_type(eltype(T)), depth + 1)
    typing_record(T) && return any(F -> typable(contract_type(F), depth + 1), fieldtypes(T))
    return false
end

function field_text(ctx, name, @nospecialize(T), k)
    n = fieldcount(T)
    if record_type(T)
        return "($(record_namespace!(ctx, T)).$(something(lean_ident(string(fieldname(T, k))), "f$k")) $name)"
    end
    return n == 1 ? name : "($name)$(field_projection(n, k))"
end

function typing_text(ctx, name, @nospecialize(T), depth = 0)
    isfixed(T) && return "IntTy.$(INT_TYPES[T]).InRange $name"
    if T <: Vector
        e = depth == 0 ? "e'" : "e$(depth)'"
        return "∀ $e ∈ $name, $(typing_text(ctx, e, contract_type(eltype(T)), depth + 1))"
    end
    parts = String[]
    for (k, F) in enumerate(fieldtypes(T))
        F = contract_type(F)
        typable(F) && push!(parts, typing_text(ctx, field_text(ctx, name, T, k), F, depth))
    end
    return conjoin(parts)
end

function typing_hypothesis(env)
    isempty(env.used) && return nothing
    return conjoin([typing_text(env.ctx, n, env.typed[n]) for n in sort!(collect(env.used))])
end

function argument_typing(env, t::Term, @nospecialize(T))
    T = contract_type(T)
    if isfixed(T)
        return entailed_range(env, t, typemin(T), typemax(T))
    elseif typable(T)
        used = typed_path(env, t, true)
        used !== nothing && t.T == T && return used
        op = unalias(t).operation
        if op isa ContractOperation{:product} && typing_record(T) && t.T == T
            out = String[]
            for (k, p) in enumerate(first(op.operands))
                F = contract_type(fieldtype(T, k))
                typable(F) || continue
                u = argument_typing(env, p, F)
                u === nothing && return nothing
                append!(out, u)
            end
            return out
        elseif op isa ContractOperation{:slice} && t.T == T
            return argument_typing(env, first(op.operands), T)
        elseif T <: Vector && isfixed(eltype(T))
            b = element_bounds(env, t, true)
            return within(b, typemin(eltype(T)), typemax(eltype(T))) ? b.used : nothing
        end
    end
    return nothing
end

SpecEnv(ctx, fn::FnInfo; exact = false) =
    SpecEnv(ctx; scope = which(fn.sig).module, exact, statics = static_parameters(fn))

static_parameters(fn::FnInfo) = static_parameters(which(fn.sig), fn.ci.parent, fn.sig)

function static_parameters(method::Method, mi, called)
    sig = method.sig
    params = Dict{Symbol,Any}()
    sig isa UnionAll || return params
    mi isa Core.MethodInstance && mi.def === method ||
        unsupported("cannot identify the static parameters of $(sig_string(called))")
    for val in mi.sparam_vals
        sig isa UnionAll && !haskey(params, sig.var.name) ||
            unsupported("ambiguous static parameters in $(sig_string(called))")
        params[sig.var.name] = val
        sig = sig.body
    end
    sig isa UnionAll && unsupported("unbound static parameters in $(sig_string(called))")
    return params
end

function shadowed!(env, name)
    name isa Symbol && name in env.locals && !haskey(env.vars, name) &&
        unsupported("`$name` in a contract: the method assigns a local variable of this name")
end

function named_constant(env, name)
    name isa Symbol && !haskey(env.vars, name) || return nothing
    shadowed!(env, name)
    haskey(env.statics, name) && return Some(env.statics[name])
    mod = env.scope
    return isdefined(mod, name) && isconst(mod, name) ? Some(getglobal(mod, name)) : nothing
end

const FRESH = Ref(0)
function fresh(env, base)
    b = ContractBinder(base, "$(something(lean_ident(string(base)), "x"))_$(FRESH[] += 1)'")
    push!(env.binders, b)
    return b
end

contract_type(@nospecialize(T)) =
    (k = modelled(T)) !== nothing ? contract_type(CURRENT_MODELS[][k][2]) :
    T isa DataType && T <: Vector ? Vector{contract_type(eltype(T))} : T

function rep(@nospecialize(T))
    T = contract_type(T)
    scalar = scalar_type(T)
    scalar === nothing || return scalar.lean
    T === VjlReal && return "ℝ"
    dict_type(T) && return "Vjl.IntDict.Entries"
    matrix_type(T) && return "(Vjl.MatrixValue $(rep(eltype(T))))"
    T isa DataType && T <: Vector && return "(List $(rep(eltype(T))))"
    if T isa DataType && ((T <: Tuple && !Base.isvatuple(T)) || (isstructtype(T) && isconcretetype(T) && plain_struct(T)))
        fs = collect(fieldtypes(T))
        isempty(fs) && return "Unit"
        r = rep(fs[end])
        for F in reverse(fs[1:end-1])
            r = "($(rep(F)) × $r)"
        end
        return r
    end
    unsupported("values of type $T in a contract")
end

isint(@nospecialize(T)) = isfixed(T) || T === BigInt
intlit(v::Integer) = "($v : Int)"
int_range(T, x) = "IntTy.$(INT_TYPES[T]).InRange $x"
paren(s) = "($s)"
conjoin(xs) = isempty(xs) ? "True" : join(map(paren, xs), " ∧ ")
cat_defs(ts...) = reduce(vcat, (t.defs for t in ts); init = String[])


function base_method(f, Ts...)
    m = try
        which(f, Tuple{Ts...})
    catch
        return false
    end
    return standard_method(f, Ts, m)
end

function require_base_method(f, Ts...)
    base_method(f, Ts...) || unsupported("$f on ($(join(Ts, ", "))) in a contract: the program redefines it")
end

function require_array_iteration(T)
    require_base_method(iterate, T)
    require_base_method(iterate, T, Int64)
    require_base_method(length, T)
    require_base_method(getindex, T, Int64)
end

function require_array_indices(T)
    require_base_method(eachindex, T)
    require_base_method(eachindex, IndexLinear, T)
    require_base_method(Base.axes1, T)
    require_base_method(axes, T)
    require_base_method(size, T)
end

function builtin_name(env, f)
    f isa Symbol || return
    shadowed!(env, f)
    mod = env.scope
    f === :old && (isdefined(mod, :old) || haskey(env.vars, :old) || haskey(env.statics, :old)) &&
        unsupported("`old` in a contract: the program defines this name")
    f in READ_BY_NAME || return
    (haskey(env.vars, f) || haskey(env.statics, f)) &&
        unsupported("`$f` in a contract: a variable of the contract has this name")
    isdefined(mod, f) && getglobal(mod, f) === getglobal(Base, f) ||
        unsupported("`$f` in a contract: the program gives this name another meaning")
end

function julia_eq(@nospecialize(T), seen = Any[])
    (isint(T) || T === Bool || T === String || T === Nothing) && return true
    T isa DataType && isconcretetype(T) || return false
    T in seen && return true
    push!(seen, T)
    base_method(==, T, T) || return false
    if T <: Vector
        require_array_iteration(T)
        require_array_indices(T)
        return julia_eq(eltype(T), seen)
    end
    T <: Tuple && return all(F -> julia_eq(F, seen), fieldtypes(T))
    return plain_struct(T) && isbitstype(T) && !holds_float(T)
end

function deep_value(env, t::Term)
    t = unalias(t)
    op = t.operation
    op isa ContractOperation{:variable} && return string(first(op.operands)) in env.deep
    op isa ContractOperation{:field} && return deep_value(env, first(op.operands))
    op isa ContractOperation{:product} && return all(p -> deep_value(env, p), first(op.operands))
    op isa ContractOperation{:if} && return deep_value(env, op.operands[2]) && deep_value(env, op.operands[3])
    op isa ContractOperation{:let} && return deep_value(env, op.operands[2])
    op isa ContractOperation{:list} && return all(p -> deep_value(env, p), first(op.operands))
    return op isa Union{ContractOperation{:boolean},ContractOperation{:integer},ContractOperation{:foldedInteger},
                        ContractOperation{:float},ContractOperation{:string},ContractOperation{:unit},
                        ContractOperation{:integerLimit}}
end

unreadable_global(env, name) =
    haskey(env.unreadable, name) &&
        unsupported("the global `$name` in a contract: contracts cannot read a global of type $(env.unreadable[name])")

function readable(env, t::Term)
    deep_value(env, t) && nested_view(env.ctx, t.T) !== nothing && return
    readable(env, t.T)
end

function readable(env, @nospecialize(T); nested = false)
    T === VjlReal && return
    env.exact && return
    hidden = try
        nested ? opaque(pure_view(env.ctx, T)) : view_of(env.ctx, T).opaque
    catch e
        e isa Unsupported || rethrow()
        return
    end
    hidden &&
        unsupported("a $T in a contract: it holds a value that contracts cannot read (a vector inside a tuple or a struct, or an untyped value)")
end

fits_type(@nospecialize(S), @nospecialize(T)) = S === T || T === BigInt ||
    isfixed(S) && isfixed(T) && typemin(T) <= typemin(S) && typemax(S) <= typemax(T)

function result_type(f, Ts...)
    require_base_method(f, Ts...)
    return inferred_type(f, Ts...)
end

function inferred_type(f, Ts...)
    R = Core.Compiler.return_type(f, Tuple{Ts...})
    isconcretetype(R) || unsupported("$f on ($(join(Ts, ", "))) in a contract")
    return R
end

function project(x::Term, @nospecialize(T), k)
    n = fieldcount(T)
    1 <= k <= n || unsupported("field $k of $T")
    return field_term(x.operation, x, contract_type(fieldtype(T, k)), k, n)
end

field_term(::ContractOperation, x, T, k, n) = term(T, :field, x, k, n)

record_type(@nospecialize(T)) = T isa DataType && !(T <: Tuple) && isstructtype(T) && isconcretetype(T) && plain_struct(T)

function record_label(@nospecialize(T))
    T <: NamedTuple && return "Named_" * join((something(lean_ident(string(f)), "f$k") for (k, f) in enumerate(fieldnames(T))), "_")
    return join([something(lean_ident(string(nameof(T))), "Record"); map(label_part, collect(T.parameters))], "_")
end

function label_part(@nospecialize(p))
    p isa DataType && return record_label(p)
    s = string(p)
    return occursin(r"^[A-Za-z0-9_]+$", s) ? s : bytes2hex(codeunits(s))
end

function record_namespace!(ctx, @nospecialize(T))
    key = (:record, T)
    haskey(ctx.specdefs, key) && return ctx.specdefs[key].name
    fs = collect(fieldtypes(T))
    n = length(fs)
    types = [named_rep(ctx, F) for F in fs]
    whole = isempty(types) ? "Unit" : foldr((a, b) -> "($a × $b)", types[1:end-1]; init = types[end])
    base = "Specs." * record_label(T)
    taken = Set(d.name for d in values(ctx.specdefs))
    name = base
    k = 1
    while name in taken
        k += 1
        name = "$(base)_$k"
    end
    io = IOBuffer()
    vars = ["a$k'" for k in 1:n]
    binders = join(("($v : $t)" for (v, t) in zip(vars, types)), " ")
    tuple = n == 1 ? only(vars) : "(" * join(vars, ", ") * ")"
    println(io, "@[reducible] def $name : Type := $whole\n")
    for (k, f) in enumerate(fieldnames(T))
        field = something(lean_ident(string(f)), "f$k")
        println(io, "@[reducible] def $name.$field (r' : $name) : $(types[k]) := r'$(field_projection(n, k))\n")
        n == 1 || println(io, "@[simp] theorem $name.$(field)_mk $binders : $name.$field $tuple = $(vars[k]) := rfl\n")
    end
    push!(ctx.specdef_text, String(take!(io)))
    ctx.specdefs[key] = SpecDef(name, T, false, "", "", false, :record)
    return name
end

function named_rep(ctx, @nospecialize(T))
    T = contract_type(T)
    record_type(T) && return record_namespace!(ctx, T)
    T isa DataType && T <: Vector && return "(List $(named_rep(ctx, eltype(T))))"
    return rep(T)
end

function record_name(ctx, @nospecialize(T))
    T = contract_type(T)
    if record_type(T)
        d = get(ctx.specdefs, (:record, T), nothing)
        return d === nothing ? nothing : d.name
    end
    if T isa DataType && T <: Vector
        e = record_name(ctx, eltype(T))
        return e === nothing ? nothing : "(List $e)"
    end
    return nothing
end

function named_field(env, p::Term, @nospecialize(T))
    p.operation isa ContractOperation{:field} && record_type(T) || return p
    x, k, n = p.operation.operands
    field = something(lean_ident(string(fieldname(T, k))), "f$k")
    return term(p.T, :field, x, k, n, "$(record_namespace!(env.ctx, T)).$field")
end

named_component(a) = (a isa Expr && a.head === :(=) && a.args[1] isa Symbol) ||
    (a isa Expr && a.head === :parameters && all(k -> k isa Expr && k.head === :kw && k.args[1] isa Symbol, a.args))

function named_tuple(env, args)
    pairs = Pair{Symbol,Any}[]
    for a in args
        if a.head === :parameters
            append!(pairs, [k.args[1] => k.args[2] for k in a.args])
        else
            push!(pairs, a.args[1] => a.args[2])
        end
    end
    names = Tuple(first.(pairs))
    allunique(names) || unsupported("a named tuple with a repeated field in a contract")
    parts = [value(env, v) for (_, v) in pairs]
    T = NamedTuple{names,Tuple{(p.T for p in parts)...}}
    return term(T, :product, parts, fill(nothing, length(parts)), false, fill(false, length(parts)))
end

function constant_binding(env, ex)
    if ex isa Symbol
        v = named_constant(env, ex)
        v === nothing && unsupported("$ex in a contract: expected a constant type name")
        return something(v)
    elseif ex isa Expr && ex.head === :. && length(ex.args) == 2 && ex.args[2] isa QuoteNode
        mod, name = constant_binding(env, ex.args[1]), ex.args[2].value
    else
        unsupported("$ex in a contract: expected a constant type name")
    end
    mod isa Module && name isa Symbol && isdefined(mod, name) && isconst(mod, name) ||
        unsupported("$ex in a contract: expected a constant type name")
    return getglobal(mod, name)
end

function resolve_type(env, ex)
    v = constant_binding(env, ex)
    v isa Type || unsupported("$ex is not a type")
    return contract_type(v)
end

const FOLDABLE = Dict{Symbol,Any}(:+ => +, :- => -, :* => *, :^ => ^, :÷ => div, :div => div,
    :% => rem, :rem => rem, :mod => mod, :fld => fld, :abs => abs, :min => min, :max => max, :big => big)

function constant(env, ex)
    ex isa Integer && !(ex isa Bool) && return Some(ex)
    ex isa Expr && ex.head === :call && ex.args[1] isa Symbol && haskey(FOLDABLE, ex.args[1]) || return nothing
    builtin_name(env, ex.args[1])
    vals = Any[]
    for a in ex.args[2:end]
        c = constant(env, a)
        c === nothing && return nothing
        push!(vals, something(c))
    end
    f = FOLDABLE[ex.args[1]]
    require_base_method(f, map(typeof, vals)...)
    f === (^) && length(vals) == 2 && vals[2] < 0 && return nothing
    v = try
        f(map(big, vals)...)
    catch
        return nothing
    end
    isint(typeof(v)) || return nothing
    T = try
        typeof(f(vals...))
    catch
        reduce(promote_type, map(typeof, vals))
    end
    isint(T) || return nothing
    isfixed(T) && !(typemin(T) <= v <= typemax(T)) && return nothing
    return Some(T(v))
end

function conditional(env, ex, branch)
    length(ex.args) == 3 || unsupported("an if or elseif in a contract needs an else branch")
    test, yes, no = ex.args
    known = length(env.facts)
    c = cond(env, test)
    a = with_guard(() -> branch(env, yes), env, c)
    b = branch === cond || c.total ? with_guard(() -> branch(env, no), env, c; negated = true) :
        without_required(() -> branch(env, no), env, known)
    a isa Cond && return predicate(:if, c, a, b)
    a.T === b.T || unsupported("the branches of `$ex` have types $(a.T) and $(b.T)")
    return term(a.T, :if, c, a, b, env.exact)
end

function value(env::SpecEnv, ex)::Term
    if !(ex isa Integer) && (c = constant(env, ex)) !== nothing
        v = something(c)
        expression = ex.args[1] in (:+, :-, :*, :^) ? call_value(env, ex) : nothing
        return term(typeof(v), :foldedInteger, v, expression)
    end
    ex isa Expr && ex.head === :return && unsupported("a return before the end of a contract expression")
    if ex isa Bool
        return term(Bool, :boolean, ex)
    elseif ex isa Float64
        return term(Float64, :float, ex)
    elseif ex isa Integer
        T = typeof(ex)
        isint(T) || unsupported("the literal $ex in a contract")
        return term(T, :integer, ex, false)
    elseif ex isa String
        return term(String, :string, ex)
    elseif ex isa Symbol
        if haskey(env.vars, ex)
            t = env.vars[ex]
            get(env.reassigned, ex, nothing) === t &&
                unsupported("`$ex` in a postcondition: the method assigns this parameter; write old($ex) for its entry value")
            t.T isa DataType && isstructtype(t.T) && !(t.T <: Vector) || readable(env, t)
            return t
        end
        unreadable_global(env, ex)
        binding = named_constant(env, ex)
        if ex !== :result && binding !== nothing
            c = something(binding)
            c isa Float64 && return value(env, c)
            c === nothing && return term(Nothing, :unit)
            c isa Bool && return value(env, c)
            isint(typeof(c)) && return value(env, c)
        end
        unsupported("`$ex` in a contract is not a parameter, local variable, integer constant or `result`")
    elseif ex isa QuoteNode
        unsupported("the symbol $(ex.value) in a contract")
    end
    ex isa Expr || unsupported("`$ex` in a contract")
    h = ex.head
    if h in (:&&, :||, :comparison) || (h === :call && ex.args[1] in COND_HEADS)
        return bool_value(env, cond(env, ex))
    elseif h in (:if, :elseif)
        return conditional(env, ex, value)
    elseif h === :block
        return contract_block(env, ex.args, value)
    elseif h === :tuple && !isempty(ex.args) && all(named_component, ex.args)
        return named_tuple(env, ex.args)
    elseif h === :tuple
        parts = [value(env, a) for a in ex.args]
        T = Tuple{(p.T for p in parts)...}
        return term(T, :product, parts, fill(nothing, length(parts)), false, fill(false, length(parts)))
    elseif h === :vect
        return list_literal(env, nothing, ex.args)
    elseif h === :vcat
        return concatenation(env, ex.args)
    elseif h === :comprehension
        return generator_value(env, only(ex.args), false)
    elseif h === :ref
        return index(env, ex)
    elseif h === :.
        x = value(env, ex.args[1])
        f = ex.args[2]
        f isa QuoteNode || unsupported("`$ex` in a contract")
        T = x.T
        T isa DataType && isstructtype(T) || unsupported("field access on $T")
        hasfield(T, f.value) || unsupported("$T has no field $(f.value)")
        base_method(getproperty, T, Symbol) || unsupported("field access on $T, which defines getproperty")
        p = named_field(env, project(x, T, Base.fieldindex(T, f.value)), T)
        deep_value(env, x) || readable(env, fieldtype(T, f.value); nested = true)
        return p
    elseif h === :call
        return call_value(env, ex)
    elseif h === :macrocall
        unsupported("a macro inside a contract")
    end
    unsupported("`$ex` in a contract")
end

const CONTRACT_DECISION = "(by set_option synthInstance.maxSize 65536 in set_option synthInstance.maxHeartbeats 400000 in infer_instance)"

function bool_value(env, c::Cond)
    return term(Bool, :truthValue, c, env.exact)
end

function contract_block(env, stmts, read_result)
    stmts = filter(s -> !(s isa LineNumberNode), stmts)
    isempty(stmts) && unsupported("an empty block in a contract")
    length(stmts) == 1 && return read_result(env, only(stmts))
    saved = copy(env.vars)
    bindings = Tuple{ContractBinder,Term}[]
    try
        for s in stmts[1:end-1]
            s isa Expr && s.head === :(=) && s.args[1] isa Symbol ||
                unsupported("only assignments may precede the value of a block in a contract")
            (haskey(saved, s.args[1]) || haskey(env.statics, s.args[1]) || isdefined(env.scope, s.args[1])) &&
                unsupported("assignment to `$(s.args[1])` in a contract: the name already stands for something")
            t = value(env, s.args[2])
            var = fresh(env, s.args[1])
            push!(bindings, (var, t))
            env.vars[s.args[1]] = term(t.T, :local, t, var)
        end
        result = read_result(env, stmts[end])
        return result isa Cond ? predicate(:let, bindings, result) : term(result.T, :let, bindings, result)
    finally
        env.vars = saved
    end
end

function list_literal(env, @nospecialize(E), elems)
    parts = [value(env, a) for a in elems]
    typed = E !== nothing
    if typed
        require_base_method(getindex, Type{E}, (p.T for p in parts)...)
    else
        isempty(parts) && unsupported("`[]` in a contract: write the element type, `Int64[]`")
        require_base_method(Base.vect, (p.T for p in parts)...)
        E = reduce(promote_type, (p.T for p in parts))
    end
    all(p -> p.T == E || (isint(p.T) && isint(E)), parts) || unsupported("a vector of $E holding other values")
    conversions = [isfixed(E) && (typed || p.T !== E) for p in parts]
    checks = [change && checked_range!(env, p, E) for (p, change) in zip(parts, conversions)]
    return term(Vector{E}, :list, parts, conversions, env.exact, checks)
end

function concatenation(env, parts)
    terms = [value(env, a) for a in parts]
    isempty(terms) && unsupported("an empty concatenation")
    require_base_method(vcat, (t.T for t in terms)...)
    types = [t.T <: Vector ? eltype(t.T) : t.T for t in terms]
    E = reduce(promote_type, types)
    all(S -> S === E || (isint(S) && isint(E)), types) || unsupported("concatenating values of different types")
    binders = [t.T <: Vector && isfixed(E) && S !== E ? fresh(env, :e) : nothing for (t, S) in zip(terms, types)]
    checks = [t.T <: Vector ? k !== nothing && !elements_fit(env, t, E) : isfixed(E) && t.T !== E && checked_range!(env, t, E)
              for (t, k) in zip(terms, binders)]
    return term(Vector{E}, :concat, terms, binders, env.exact, checks)
end

function Base.getproperty(r::Domain, key::Symbol)
    key in (:first, :last, :T, :values, :checks) && return getfield(r, key)
    if key === :defs
        defs = cat_defs(r.first, r.last)
        isfixed(r.T) && append!(defs, [int_range(r.T, x.lean) for (x, c) in zip((r.first, r.last), r.checks) if x.T !== r.T && c])
        return defs
    end
    p = key in (:lo, :lower) ? r.first : r.last
    key in (:lo, :hi) && return p.lean
    key in (:lower, :upper) || error("unknown domain projection $key")
    return isfixed(r.T) && p.T !== r.T ? converted_syntax(r.T, p) : p.syntax
end

function domain_element(r::Domain, k)
    i = contract_variable(r.values === nothing ? r.T : Int64, k)
    return r.values === nothing ? i : term(eltype(r.values.T), :index, r.values, i, :bound, false)
end

function domain(env, ex)::Domain
    ex isa Expr && ex.head === :call && builtin_name(env, ex.args[1])
    if ex isa Expr && ex.head === :call && ex.args[1] === :(:) && length(ex.args) == 3
        a, b = value(env, ex.args[2]), value(env, ex.args[3])
        isint(a.T) && isint(b.T) || unsupported("the range `$ex` in a contract")
        T = eltype(result_type(:, a.T, b.T))
        return Domain(a, b, T, nothing, (a.T !== T && checked_range!(env, a, T), b.T !== T && checked_range!(env, b, T)))
    end
    each = ex isa Expr && ex.head === :call && ex.args[1] === :eachindex && length(ex.args) == 2
    v = value(env, each ? ex.args[2] : ex)
    v.T isa DataType && v.T <: Vector || unsupported(each ? "eachindex of $(v.T)" : "iteration over $(v.T) in a contract")
    each ? require_array_indices(v.T) : require_array_iteration(v.T)
    return Domain(term(Int64, :integer, 1, true), term(Int64, :length, v), Int64, each ? nothing : v)
end

function binder(spec)
    spec isa Expr && spec.head === :(=) && spec.args[1] isa Symbol ||
        unsupported("`$spec`: iterate with a single variable, `k in a:b`")
    return spec.args[1], spec.args[2]
end

function generator_parts(g)
    g isa Expr && g.head === :generator && length(g.args) == 2 ||
        unsupported("a contract generator must have a single iterator")
    return g.args[1], g.args[2]
end

function generator_value(env, generator, sum)
    body, spec = generator_parts(generator)
    var, iter = binder(spec)
    dom = domain(env, iter)
    k = fresh(env, var)
    t = with_var(env, var, dom, k) do env2
        value(env2, body)
    end
    T = if sum
        isint(t.T) || unsupported("sum of $(t.T)")
        t.T <: Base.BitSignedSmall ? Int64 : t.T <: Base.BitUnsignedSmall ? UInt64 : t.T
    else
        Vector{t.T}
    end
    return term(T, :generator, sum, dom, t, k, env.exact)
end

function with_var(f, env, var, dom::Domain, k)
    saved = copy(env.vars)
    count = length(env.facts)
    elem = domain_element(dom, k)
    env.vars[var] = elem
    if dom.values === nothing && isint(dom.T)
        append!(env.facts, relation_facts(:<=, dom.first, elem), relation_facts(:<=, elem, dom.last))
    end
    try
        return f(env)
    finally
        env.vars = saved
        resize!(env.facts, count)
    end
end

function index(env, ex)
    target = ex.args[1]
    if named_constant(env, target) !== nothing
        any(a -> :end in free_symbols(a), ex.args[2:end]) && unsupported("`end` inside a typed vector literal in a contract")
        return list_literal(env, resolve_type(env, target), ex.args[2:end])
    end
    v = value(env, target)
    if dict_type(v.T)
        length(ex.args) == 2 && !(:end in free_symbols(ex.args[2])) || unsupported("a dictionary index in a contract takes one key")
        k = value(env, ex.args[2])
        isint(k.T) || unsupported("a $(k.T) key for a $(v.T) in a contract")
        require_base_method(getindex, v.T, k.T)
        return term(valtype(v.T), :vocabulary, :dict_index, [v, k], true)
    end
    if matrix_type(v.T)
        length(ex.args) == 3 || unsupported("a matrix contract index needs a row and a column")
        any(a -> :end in free_symbols(a), ex.args[2:3]) && unsupported("`end` in a matrix index in a contract")
        i, j = (value(env, k) for k in ex.args[2:3])
        i.T === Int64 && j.T === Int64 || unsupported("matrix indices other than Int64 in a contract")
        require_base_method(getindex, v.T, i.T, j.T)
        return term(eltype(v.T), :matrixGet, v, i, j, env.exact)
    end
    length(ex.args) == 2 || unsupported("multi-dimensional indexing in a contract")
    T = v.T
    if T isa DataType && T <: Tuple
        i = ex.args[2]
        i isa Integer || unsupported("a tuple index that is not a literal")
        require_base_method(getindex, T, typeof(i))
        p = project(v, T, i)
        deep_value(env, v) || readable(env, fieldtype(T, i); nested = true)
        return p
    end
    T isa DataType && T <: Vector || unsupported("indexing a $T in a contract")
    saved = get(env.vars, :end, nothing)
    env.vars[:end] = term(Int64, :length, v)
    try
        i = ex.args[2]
        if :end in free_symbols(i)
            require_base_method(lastindex, T)
            require_array_indices(T)
        end
        if i isa Expr && i.head === :call && i.args[1] === :(:) && length(i.args) == 3
            r = domain(env, i)
            require_base_method(getindex, T, UnitRange{r.T})
            return slice_term(env, v, r)
        end
        k = value(env, i)
        isint(k.T) || unsupported("an index of type $(k.T)")
        require_base_method(getindex, T, k.T)
        return index_term(env, v, k, contract_type(eltype(T)))
    finally
        saved === nothing ? delete!(env.vars, :end) : (env.vars[:end] = saved)
    end
end

one_term() = term(Int64, :integer, 1, true)

function need_range!(env, t::Term, lo, hi)
    guaranteed(env, t, lo, hi) && return false
    required!(env, range_facts(t, lo, hi))
    return true
end

checked_range!(env, t::Term, @nospecialize(T)) = isfixed(T) ? need_range!(env, t, typemin(T), typemax(T)) : false

function index_term(env, v::Term, k::Term, @nospecialize(E))
    len = term(Int64, :length, v)
    low = holds_le(env, difference(one_term(), k))
    high = holds_le(env, difference(k, len))
    mode = low && high ? :known : :checked
    t = term(E, :index, v, k, mode, env.exact)
    mode === :known || required!(env, [relation_facts(:<=, one_term(), k); relation_facts(:<=, k, len)])
    return t
end

function edge_term(env, v::Term, k::Term, @nospecialize(E))
    len = term(Int64, :length, v)
    known = holds_le(env, difference(one_term(), len))
    t = term(E, :index, v, k, known ? :known : :edge, env.exact)
    known || required!(env, relation_facts(:<=, one_term(), len))
    return t
end

function slice_term(env, v::Term, r::Domain)
    len = term(Int64, :length, v)
    inside = holds_all(env, [difference(one_term(), r.first), difference(r.last, len)])
    empty = inside || holds_le(env, add_form(difference(r.last, r.first), constant_form(1)))
    return term(v.T, :slice, v, r, env.exact, !(inside || empty))
end

const ARITH = Dict{Symbol,Any}(:+ => +, :- => -, :* => *)
const DIVISION = Dict{Symbol,Tuple{Any,Symbol}}(
    :÷ => (div, :div), :div => (div, :div), :% => (rem, :rem), :rem => (rem, :rem),
    :fld => (fld, :fld), :mod => (mod, :mod))
const RELATIONS = Dict(:(==) => "=", :(!=) => "≠", :≠ => "≠", :< => "<", :<= => "≤", :≤ => "≤",
                       :> => ">", :>= => "≥", :≥ => "≥")
const COND_HEADS = union(keys(RELATIONS), [:!, :in, :∈, :∉, :isempty, :all, :any, :iszero, :isodd, :iseven])

const BITWISE = Dict(:& => :and, :| => :or, :xor => :xor, :⊻ => :xor)
const SHIFTS = (:<<, :>>, :>>>)

const READ_BY_NAME = union(keys(ARITH), keys(DIVISION), COND_HEADS, keys(BITWISE), SHIFTS,
    [:/, :sqrt, :Float64, :isnan, :isfinite, :isequal, :decompose],
    [:~, :^, :abs, :min, :max, :big, :BigInt, :typemin, :typemax, :length, :size, :first, :last, :sum, :count, :eachindex, :(:)],
    [:maximum, :minimum, :findfirst, :something, :isnothing, :(===), :(!==), :haskey, :get])

function call_value(env, ex)
    f = ex.args[1]
    args = ex.args[2:end]
    builtin_name(env, f)
    any(a -> a isa Expr && a.head in (:parameters, :kw), args) && unsupported("keyword arguments in a contract")
    n = length(args)
    if f === :VjlReal && n == 1
        named_constant(env, f) === Some(VjlReal) ||
            unsupported("the program gives VjlReal another meaning")
        return math_real(env, value(env, only(args)))
    elseif f === :gamma && n == 1
        a = value(env, only(args))
        if real_arithmetic(a)
            (haskey(env.vars, f) || haskey(env.statics, f) || isdefined(env.scope, f)) &&
                unsupported("the program gives gamma another meaning")
            push!(env.ctx.spec_imports, "Mathlib.Analysis.SpecialFunctions.Gamma.Basic")
            return real_term(env, :gamma, [a], VjlReal)
        end
        isdefined(env.scope, f) || unsupported("gamma requires a VjlReal argument")
    end
    if f === :size && n == 2
        a, d = (value(env, x) for x in args)
        matrix_type(a.T) && d.T === Int64 || unsupported("size($(a.T), $(d.T)) in a contract")
        require_base_method(size, a.T, d.T)
        return term(Int64, :dimension, a, d, env.exact)
    end
    if f === :old
        n == 1 && args[1] isa Symbol || unsupported("`old` takes a variable")
        unreadable_global(env, args[1])
        haskey(env.olds, args[1]) || unsupported("old($(args[1])): only parameters and globals have an entry value")
        return env.olds[args[1]]
    elseif f in (:+, :*) && n > 2
        return value(env, Expr(:call, f, Expr(:call, f, args[1:end-1]...), args[end]))
    elseif (f isa Symbol && haskey(ARITH, f) || f === :/) && n == 2
        a, b = value(env, args[1]), value(env, args[2])
        real_arithmetic(a, b) && return real_binary(env, f, a, b)
        if a.T === Float64 && b.T === Float64
            require_base_method(getglobal(Base, f), a.T, b.T)
            op = f === :+ ? "add" : f === :- ? "sub" : f === :* ? "mul" : "div"
            return term(Float64, :floatBinary, Symbol(op), a, b)
        end
        f === :/ && unsupported("/ in a contract needs two Float64 arguments")
        isint(a.T) && isint(b.T) || unsupported("$f on $(a.T) and $(b.T) in a contract")
        T = result_type(ARITH[f], a.T, b.T)
        op = f === :+ ? :add : f === :- ? :sub : :mul
        return term(T, :intBinary, op, a, b, false, false, false)
    elseif f === :- && n == 1
        a = value(env, args[1])
        real_arithmetic(a) && return real_term(env, :realNeg, [math_real(env, a)], VjlReal)
        if a.T === Float64
            require_base_method(-, a.T)
            arg = args[1]
            literal = something(named_constant(env, arg), arg)
            return term(Float64, :floatUnary, :neg, a, literal isa Float64, false)
        end
        isint(a.T) || unsupported("- on $(a.T)")
        return term(a.T, :intUnary, :neg, a)
    elseif f === :+ && n == 1
        a = value(env, args[1])
        real_arithmetic(a) && return math_real(env, a)
        isint(a.T) || a.T === Float64 || unsupported("+ on $(a.T)")
        require_base_method(+, a.T)
        return a
    elseif f isa Symbol && haskey(DIVISION, f) && n == 2
        jf, op = DIVISION[f]
        a, b = value(env, args[1]), value(env, args[2])
        isint(a.T) && isint(b.T) || unsupported("$f on $(a.T) and $(b.T)")
        T = result_type(jf, a.T, b.T)
        check = !nonzero(env, b)
        check && required!(env, [Fact(linear(b), true)])
        return term(T, :intBinary, op, a, b, false, env.exact, check)
    elseif f === :^ && n == 2
        a, b = value(env, args[1]), value(env, args[2])
        if real_arithmetic(a)
            isint(b.T) || unsupported("a VjlReal power needs an integer exponent")
            return real_term(env, :realPow, [math_real(env, a), b], VjlReal)
        end
        isint(a.T) && isint(b.T) || unsupported("^ on $(a.T) and $(b.T)")
        T = result_type(^, a.T, b.T)
        exponent = args[2] isa Integer && args[2] ≥ 0
        return term(T, :intBinary, :pow, a, b, exponent, env.exact, need_range!(env, b, 0, nothing))
    elseif f isa Symbol && haskey(BITWISE, f) && n == 2
        a, b = value(env, args[1]), value(env, args[2])
        op = BITWISE[f]
        a.T === Bool && b.T === Bool && return term(Bool, :bitwise, op, a, b, false, false, false)
        isfixed(a.T) && a.T === b.T ||
            unsupported("$f on $(a.T) and $(b.T) in a contract: both sides need the same fixed-width integer type")
        return term(a.T, :bitwise, op, a, b, false, false, false)
    elseif f in SHIFTS && n == 2
        a, b = value(env, args[1]), value(env, args[2])
        isfixed(a.T) && isint(b.T) || unsupported("$f on $(a.T) and $(b.T) in a contract")
        op = f === :<< ? :shl : f === :>>> || a.T <: Unsigned ? :lshr : :ashr
        return term(a.T, :bitwise, op, a, b, env.exact, need_range!(env, b, 0, typemax(Int64)),
                    op === :ashr && checked_range!(env, a, a.T))
    elseif f === :~ && n == 1
        a = value(env, args[1])
        isfixed(a.T) || unsupported("~ on $(a.T) in a contract")
        return term(a.T, :complement, a)
    elseif f === :abs && n == 1
        a = value(env, args[1])
        real_arithmetic(a) && return real_term(env, :realAbs, [math_real(env, a)], VjlReal)
        if a.T === Float64
            require_base_method(abs, a.T)
            return term(Float64, :floatUnary, :abs, a, false, false)
        end
        isint(a.T) || unsupported("abs on $(a.T)")
        return term(a.T, :intUnary, :abs, a)
    elseif f === :sqrt && n == 1
        a = value(env, only(args))
        a.T === Float64 || unsupported("sqrt of $(a.T) in a contract")
        require_base_method(sqrt, a.T)
        return term(Float64, :floatUnary, :sqrt, a, false, env.exact)
    elseif f === :Float64 && n == 1
        a = value(env, only(args))
        a.T === Float64 && return a
        a.T === Int64 || unsupported("Float64 of $(a.T) in a contract")
        require_base_method(Float64, a.T)
        return term(Float64, :floatOfInt, a)
    elseif f in (:isnan, :isfinite) && n == 1
        a = value(env, only(args))
        a.T === Float64 || unsupported("$f of $(a.T) in a contract")
        require_base_method(getglobal(Base, f), a.T)
        op = f === :isnan ? :isNaN : :isFinite
        return term(Bool, :floatUnary, op, a, false, false)
    elseif f === :decompose && n == 1
        a = value(env, only(args))
        a.T === Float64 || unsupported("decompose of $(a.T) in a contract")
        require_base_method(Base.decompose, Float64)
        return term(NTuple{3,Int64}, :floatUnary, :decompose, a, false, false)
    elseif f === :isequal && n == 2
        a, b = value(env, args[1]), value(env, args[2])
        a.T === Float64 && b.T === Float64 || unsupported("isequal in a contract needs two Float64 arguments")
        require_base_method(isequal, a.T, b.T)
        return term(Bool, :floatBinary, :isequal, a, b)
    elseif f in (:min, :max) && n == 2
        a, b = value(env, args[1]), value(env, args[2])
        isint(a.T) && isint(b.T) || unsupported("$f on $(a.T) and $(b.T)")
        T = result_type(f === :min ? min : max, a.T, b.T)
        fits_type(a.T, T) || (a = term(T, :convert, a, env.exact, checked_range!(env, a, T)))
        fits_type(b.T, T) || (b = term(T, :convert, b, env.exact, checked_range!(env, b, T)))
        return term(T, :intBinary, f, a, b, false, false, false)
    elseif f in (:big, :BigInt) && n == 1
        a = value(env, args[1])
        isint(a.T) || unsupported("big on $(a.T)")
        return term(BigInt, :asBig, a)
    elseif f in (:typemin, :typemax) && n == 1
        T = resolve_type(env, args[1])
        isfixed(T) || unsupported("$f($T)")
        ismin = f === :typemin
        require_base_method(ismin ? typemin : typemax, Type{T})
        return term(T, :integerLimit, ismin ? :min : :max)
    elseif f === :length && n == 1
        v = value(env, args[1])
        if dict_type(v.T)
            require_base_method(length, v.T)
            return term(Int64, :vocabulary, :dict_length, [v], false)
        end
        if matrix_type(v.T)
            require_base_method(length, v.T)
            return term(Int64, :matrixLength, v)
        end
        v.T === String && return term(Int64, :strLength, v)
        v.T isa DataType && v.T <: Vector || unsupported("length of $(v.T) in a contract")
        require_base_method(length, v.T)
        return term(Int64, :length, v)
    elseif f in (:first, :last) && n == 1
        v = value(env, args[1])
        v.T isa DataType && v.T <: Vector || unsupported("$f of $(v.T)")
        require_base_method(getglobal(Base, f), v.T)
        require_base_method(getindex, v.T, Int64)
        f === :last && require_base_method(lastindex, v.T)
        require_array_indices(v.T)
        i = f === :first ? term(Int64, :integer, 1, true) : term(Int64, :length, v)
        return edge_term(env, v, i, contract_type(eltype(v.T)))
    elseif f === :sum && n == 1
        return sum_value(env, args[1])
    elseif f in (:maximum, :minimum) && n in (1, 2)
        return extremum(env, f, args)
    elseif f === :something && n == 2
        return first_index(env, args)
    elseif f === :haskey && n == 2
        d, k = value(env, args[1]), value(env, args[2])
        dict_type(d.T) && isint(k.T) || unsupported("haskey($(d.T), $(k.T)) in a contract")
        require_base_method(haskey, d.T, k.T)
        return term(Bool, :vocabulary, :haskey, [d, k], false)
    elseif f === :get && n == 3
        d, k, x = (value(env, a) for a in args)
        dict_type(d.T) && isint(k.T) || unsupported("get($(d.T), $(k.T), $(x.T)) in a contract")
        x.T === valtype(d.T) || unsupported("get(d, k, default) in a contract needs a default of type $(valtype(d.T))")
        require_base_method(get, d.T, k.T, x.T)
        return term(x.T, :vocabulary, :dict_get, [d, k, x], false)
    elseif f === :count && n in (1, 2)
        return count_value(env, args)
    elseif (binding = named_constant(env, f)) !== nothing
        g = something(binding)
        if g isa Type
            return construct(env, contract_type(g), args)
        end
        vocabulary(g) && return vocabulary_call(env, g, args)
        return spec_call(env, f, g, args)
    end
    unsupported("the call `$ex` in a contract")
end

vocabulary(g) = g === Spec.bit || g === Spec.lsb_bits || g === Spec.msb_bits || g === Spec.slice || g === Spec.bits ||
    g === Spec.reverse_bits || g === Spec.popcount || g === issorted

function vocabulary_call(env, g, args)
    parts = [value(env, a) for a in args]
    if g === Spec.bit
        length(parts) == 2 && all(p -> isint(p.T), parts) || unsupported("bit takes two integers in a contract")
        return term(Int64, :vocabulary, :bit, parts, need_range!(env, parts[2], 0, nothing))
    elseif g === Spec.lsb_bits
        length(parts) == 3 && parts[1].T === Vector{UInt8} && isint(parts[2].T) && isint(parts[3].T) ||
            unsupported("lsb_bits takes a Vector{UInt8} and two integers in a contract")
        return term(Int64, :vocabulary, :lsb_bits, parts, need_range!(env, parts[3], nothing, 63))
    elseif g === Spec.msb_bits
        length(parts) == 3 && parts[1].T === Vector{UInt8} && isint(parts[2].T) && isint(parts[3].T) ||
            unsupported("msb_bits takes a Vector{UInt8} and two integers in a contract")
        return term(Int64, :vocabulary, :msb_bits, parts, need_range!(env, parts[3], nothing, 63))
    elseif g === Spec.bits
        length(parts) == 3 && all(p -> isint(p.T), parts) || unsupported("bits takes three integers in a contract")
        return term(Int64, :vocabulary, :bits, parts,
                    (need_range!(env, parts[2], 0, nothing), need_range!(env, parts[3], 0, 63)))
    elseif g === Spec.reverse_bits
        length(parts) == 2 && all(p -> isint(p.T), parts) || unsupported("reverse_bits takes two integers in a contract")
        return term(Int64, :vocabulary, :reverse_bits, parts, need_range!(env, parts[2], 0, 63))
    elseif g === Spec.popcount
        length(parts) == 1 && isint(parts[1].T) || unsupported("popcount takes an integer in a contract")
        return term(Int64, :vocabulary, :popcount, parts, need_range!(env, parts[1], 0, nothing))
    elseif g === issorted
        length(parts) == 1 && parts[1].T isa DataType && parts[1].T <: Vector && isint(eltype(parts[1].T)) ||
            unsupported("issorted takes a vector of integers in a contract")
        require_base_method(issorted, parts[1].T)
        return term(Bool, :vocabulary, :issorted, parts, false)
    end
    length(parts) == 3 && parts[1].T isa DataType && parts[1].T <: Vector && isint(parts[2].T) && isint(parts[3].T) ||
        unsupported("slice takes a vector and two integers in a contract")
    return term(parts[1].T, :vocabulary, :slice, parts, false)
end

function mapped_list(env, args, what)
    if length(args) == 1 && args[1] isa Expr && args[1].head === :generator
        return generator_value(env, args[1], false)
    elseif length(args) == 2 && args[1] isa Expr && args[1].head === :-> && args[1].args[1] isa Symbol
        iter = args[2]
        iter isa Expr && iter.head === :call && iter.args[1] === :closedinterval &&
            unsupported("$what over a closedinterval in a contract")
        return generator_value(env, Expr(:generator, tail_value(args[1].args[2]), Expr(:(=), args[1].args[1], iter)), false)
    end
    unsupported("$what: write `$what(k -> f, xs)` or `$what(f for k in xs)`")
end

function extremum(env, f, args)
    list = if length(args) == 1 && !(args[1] isa Expr && args[1].head === :generator)
        v = value(env, args[1])
        v.T isa DataType && v.T <: Vector || unsupported("$f of $(v.T) in a contract")
        require_base_method(getglobal(Base, f), v.T)
        v
    else
        mapped_list(env, args, f)
    end
    E = eltype(list.T)
    isint(E) || unsupported("$f of $E values in a contract")
    return term(E, :vocabulary, f, [list], need_range!(env, term(Int64, :length, list), 1, nothing))
end

function findfirst_parts(env, ex)
    ex isa Expr && ex.head === :call && ex.args[1] === :findfirst && length(ex.args) == 3 || return nothing
    builtin_name(env, :findfirst)
    lam = ex.args[2]
    lam isa Expr && lam.head === :-> && lam.args[1] isa Symbol ||
        unsupported("findfirst in a contract: write `findfirst(k -> P, xs)`")
    iter = ex.args[3]
    iter isa Expr && iter.head === :call && iter.args[1] === :closedinterval &&
        unsupported("findfirst over a closedinterval in a contract")
    return lam, iter
end

function is_nothing(env, ex)
    ex === :nothing || return false
    (haskey(env.vars, :nothing) || haskey(env.statics, :nothing)) &&
        unsupported("`nothing` in a contract: a variable of the contract has this name")
    isdefined(env.scope, :nothing) && getglobal(env.scope, :nothing) === nothing ||
        unsupported("`nothing` in a contract: the program gives this name another meaning")
    return true
end

function first_index(env, args)
    parts = findfirst_parts(env, args[1])
    parts === nothing && unsupported("something in a contract takes findfirst(k -> P, xs) and a default")
    lam, iter = parts
    list = generator_value(env, Expr(:generator, tail_value(lam.args[2]), Expr(:(=), lam.args[1], iter)), false)
    eltype(list.T) === Bool || unsupported("findfirst in a contract needs a Bool predicate")
    isempty(list.operation.operands[3].defs) ||
        unsupported("findfirst in a contract needs a predicate that is defined on the whole range")
    d = value(env, args[2])
    d.T === Int64 || unsupported("something(findfirst(…), default) in a contract needs an Int64 default")
    return term(Int64, :vocabulary, :findfirst, [list, d], false)
end

function count_value(env, args)
    if length(args) == 2 && args[1] isa Expr && args[1].head === :-> && args[1].args[1] isa Symbol
        var, body = args[1].args[1], tail_value(args[1].args[2])
        iter = args[2]
    elseif length(args) == 1 && args[1] isa Expr && args[1].head === :generator
        body, spec = generator_parts(args[1])
        var, iter = binder(spec)
    else
        unsupported("count: write `count(k -> P, xs)` or `count(P for k in xs)`")
    end
    t = generator_value(env, Expr(:generator, Expr(:if, body, 1, 0), Expr(:(=), var, iter)), true)
    return t
end

function default_constructor(@nospecialize(T))
    m = try
        which(T, Tuple{fieldtypes(T)...})
    catch
        return false
    end
    code = Base.uncompressed_ast(m).code
    n = fieldcount(T)
    length(code) == 2 && code[2] isa Core.ReturnNode && code[2].val == Core.SSAValue(1) || return false
    st = code[1]
    return st isa Expr && st.head === :new && length(st.args) == n + 1 &&
           all(k -> st.args[k+1] == Core.SlotNumber(k + 1), 1:n)
end

function construct(env, @nospecialize(T), args)
    if isint(T) && length(args) == 1
        a = value(env, args[1])
        isint(a.T) || unsupported("$T($(a.T))")
        return term(T, :convert, a, env.exact, checked_range!(env, a, T))
    end
    plain_struct(T) && !ismutabletype(T) || unsupported("constructing a $T in a contract")
    length(args) == fieldcount(T) || unsupported("$T takes $(fieldcount(T)) fields")
    default_constructor(T) || unsupported("constructing a $T in a contract: it has its own constructor")
    parts = [value(env, a) for a in args]
    conversions, checks = [], Bool[]
    for (k, p) in enumerate(parts)
        F = contract_type(fieldtype(T, k))
        p.T == F || unsupported("field $k of $T given a $(p.T)")
        push!(conversions, isfixed(F) ? F : nothing)
        push!(checks, isfixed(F) && checked_range!(env, p, F))
    end
    return term(T, :product, parts, conversions, env.exact, checks)
end

function holds_float(@nospecialize(T), seen = Any[])
    T === Float64 && return true
    T isa DataType && !(T in seen) || return false
    push!(seen, T)
    T <: Vector && return holds_float(eltype(T), seen)
    return isstructtype(T) && isconcretetype(T) && any(F -> holds_float(F, seen), fieldtypes(T))
end

function sum_value(env, arg)
    if arg isa Expr && arg.head === :generator
        return generator_value(env, arg, true)
    end
    v = value(env, arg)
    v.T isa DataType && v.T <: Vector && isint(eltype(v.T)) || unsupported("sum of $(v.T)")
    S = result_type(sum, v.T)
    return term(S, :sum, v)
end

function spec_method(env, name, g, types)
    m = try
        which(g, types)
    catch
        unsupported("no method $name($(join(types.parameters, ", "))) for a contract")
    end
    specs = module_specs(env.ctx, m.module)
    k = findfirst(s -> s.name === name && s.method === m, specs)
    k === nothing && unsupported("$name is called in a contract but is not a @spec function")
    return specs[k]
end

spec_args(parts) = join((p.lean for p in parts), " ")

function packed_arguments(var, n)
    return [var * ".2"^(k-1) * (k == n ? "" : ".1") for k in 1:n]
end

struct SelfRun
    name::String
end

function call_syntax(self, d, parts, types)
    packed = pack_syntax([p.syntax for p in parts])
    args = join(packed_arguments("argv'", length(parts)), " ")
    method, runner = if self == d.name
        "recur'", "(fun _ => none)"
    elseif self isa SelfRun && self.name == d.name
        "(fun _ => Vjl.Contract.Outcome.checked default False)", "run'"
    else
        "(fun (argv' : $(rep(types))) => $(d.name).meaning $args)", "(fun (argv' : $(rep(types))) => $(d.name).run $args)"
    end
    return contract_node("call", "\"$(d.name)\"", method, runner, packed)
end

retarget(self, x) = x
retarget(self, xs::Union{Tuple,AbstractVector}) = map(x -> retarget(self, x), xs)
retarget(self, op::ContractOperation{K}) where K = ContractOperation{K}(retarget(self, op.operands))
function retarget(self, op::ContractOperation{:specCall})
    d, parts, types, current, rest... = op.operands
    return ContractOperation{:specCall}((d, retarget(self, parts), types, current == self.name ? self : current, rest...))
end
retarget(self, t::Term) = Term(t.T, retarget(self, t.operation), Ref{ValueForm}())
retarget(self, c::Cond) = Cond(retarget(self, c.operation), Ref{PredicateForm}())
retarget(self, d::Domain) =
    Domain(retarget(self, d.first), retarget(self, d.last), d.T, retarget(self, d.values), d.checks)

function run_rule(io, name, binders, args, T, syntax)
    println(io, "def $name.run $binders : Option $(rep(T)) :=\n  Vjl.Contract.Expr.run $syntax\n")
    println(io, "theorem $name.run_eq $binders : $name.run $args = ($name.meaning $args).result := by")
    println(io, "  unfold $name.run $name.meaning")
    println(io, "  apply Vjl.Contract.Expr.Agree.run_eq")
    println(io, "  vjl_runs\n")
end

function recursive_run_rule(io, name, binders, args, packed, unpacked, types, T, syntax)
    println(io, "def $name.runStep (run' : $(rep(types)) → Option $(rep(T))) $binders : Option $(rep(T)) :=\n  Vjl.Contract.Expr.run $syntax\n")
    println(io, "def $name.run $binders : Option $(rep(T)) :=\n  Vjl.Contract.Outcome.recursiveRun ",
            "(fun (argv' : $(rep(types))) => $name.measure $unpacked) ",
            "(fun run' argv' => $name.runStep run' $unpacked) $packed\n")
    println(io, "theorem $name.run_eq $binders : $name.run $args = ($name.meaning $args).result := by")
    println(io, "  apply Vjl.Contract.Outcome.recursiveRun_eq")
    println(io, "  intro run' recur' h' argv'")
    println(io, "  try dsimp only")
    println(io, "  unfold $name.runStep $name.step")
    println(io, "  apply Vjl.Contract.Expr.Agree.run_eq")
    println(io, "  vjl_runs\n")
end

function spec_cond(env, name, g, args)
    count = length(env.facts)
    parts = [value(env, a) for a in args]
    foreach(p -> readable(env, p), parts)
    types = Tuple{(p.T for p in parts)...}
    spec = spec_method(env, name, g, types)
    recursive(spec) && (resize!(env.facts, count); return nothing)
    d = spec_definition!(env, spec, types, :cond, parts)
    known = domain_known!(env, spec, d, parts)
    return predicate(:specCall, d, parts, types, env.self, known)
end

function spec_call(env, name, g, args)
    parts = [value(env, a) for a in args]
    foreach(p -> readable(env, p), parts)
    types = Tuple{(p.T for p in parts)...}
    spec = spec_method(env, name, g, types)
    d = spec_definition!(env, spec, types, :value, parts)
    known = domain_known!(env, spec, d, parts)
    return term(d.T, :specCall, d, parts, types, env.self, env.exact, known)
end

calls_itself(ex, name) =
    ex isa Expr && ((ex.head === :call && ex.args[1] === name) || any(a -> calls_itself(a, name), ex.args))
recursive(spec::SpecFun) = calls_itself(spec.body, spec.name)

struct SpecDef
    name::String
    T::Any
    ok::Bool
    binders::String
    args::String
    recursive::Bool
    kind::Symbol
    needs::Vector{Int}
    plain::Bool
end

SpecDef(name, T, ok, binders, args, rec, kind) = SpecDef(name, T, ok, binders, args, rec, kind, Int[], false)
SpecDef(name, T, ok, binders, args, rec, kind, needs) = SpecDef(name, T, ok, binders, args, rec, kind, needs, false)

function spec_domain_value(e, spec)
    spec.domain === nothing && return value(e, spec.body), nothing
    c = cond(e, spec.domain)
    body = with_guard(() -> value(e, spec.body), e, c)
    return term(body.T, :domain, c, body, e.exact), (c, body)
end

function spec_domain_cond(e, spec)
    spec.domain === nothing && return cond(e, spec.body), nothing
    c = cond(e, spec.domain)
    body = with_guard(() -> cond(e, spec.body), e, c)
    return predicate(:domain, c, body), (c, body)
end

function exact_facts(c::Cond)
    op = c.operation
    op isa ContractOperation{:total} && return exact_facts(only(op.operands))
    if op isa ContractOperation{:andThen}
        fs = map(exact_facts, op.operands)
        any(isnothing, fs) && return nothing
        return reduce(vcat, fs)
    end
    if op isa ContractOperation{:comparison} || op isa ContractOperation{:rangeMember}
        out = condition_facts!(Fact[], c, true)
        isempty(out) || any(f -> f.nonzero, out) ? nothing : out
    else
        nothing
    end
end

function domain_known!(env, spec::SpecFun, d::SpecDef, parts)
    d.plain && !env.exact || return false
    saved = copy(env.vars)
    facts = in_scope(env) do
        try
            for ((p, _), t) in zip(spec.params, parts)
                env.vars[p] = t
            end
            c = cond(env, spec.domain)
            c.total ? exact_facts(c) : nothing
        catch e
            e isa Unsupported || rethrow()
            nothing
        finally
            env.vars = saved
        end
    end
    facts === nothing && return false
    holds_all(env, [f.form for f in facts]) && return true
    required!(env, facts)
    return false
end

mutable struct SelfCall
    key::Any
    typed::Vector{Int}
    failed::Set{Int}
    uses::Dict{Int,Set{String}}
end

function spec_component(name)
    s = string(name)
    id = lean_ident(s)
    id == s && !startswith(s, "encoded_") && return s
    return "encoded_" * bytes2hex(codeunits(s))
end

function spec_argument_name(@nospecialize(T))
    scalar = scalar_type(T)
    scalar === nothing || return scalar.name
    T === VjlReal && return "real"
    T <: Vector && return "vec_" * spec_argument_name(eltype(T))
    T <: Tuple && return "tuple$(length(T.parameters))_" * join(map(spec_argument_name, T.parameters), "_")
    return "type_" * bytes2hex(codeunits(string(T)))
end

function signature_part(@nospecialize(T), qualified::Bool)
    scalar = scalar_type(T)
    scalar === nothing || return scalar.name
    T === VjlReal && return "real"
    T isa DataType && T <: Vector && return "vec_" * signature_part(eltype(T), qualified)
    T isa DataType && T <: Tuple && !(T <: NamedTuple) &&
        return "tuple$(length(T.parameters))_" * join((signature_part(P, qualified) for P in T.parameters), "_")
    T isa DataType || return "type_" * bytes2hex(codeunits(string(T)))
    label = record_label(T)
    qualified || return label
    return join((spec_component(string(m)) for m in fullname(T.name.module)), "_") * "_" * label
end

function declared_call(spec::SpecFun, types)
    g = getglobal(spec.mod, spec.name)
    length(methods(g)) == 1 || return false
    sig = spec.method.sig
    sig isa DataType || return false
    return Tuple{sig.parameters[2:end]...} == types
end

function spec_base_name(ctx, spec, types)
    base = "Specs.$(spec_component(spec.name))"
    declared_call(spec, types) && return base
    signature(q) = isempty(types.parameters) ? "noargs" : join((signature_part(T, q) for T in types.parameters), "__")
    plain = "$base.$(signature(false))"
    clash = any(k -> k isa Tuple && length(k) == 4 && k[1] === spec && k[2] != types &&
                     startswith(ctx.specdefs[k].name, plain) &&
                     ctx.specdefs[k].name in (plain, "$plain.value", "$plain.exact", "$plain.value.exact"),
                keys(ctx.specdefs))
    return clash ? "$base.$(signature(true))" : plain
end

spec_value_name(base, @nospecialize(T), typed) = (T === Bool ? "$base.value" : base) * (typed ? "" : ".exact")

struct Typing
    hyps::String
    args::String
    names::Vector{String}
end

no_typing() = Typing("", "", String[])

function typing_of(ctx, params, needs)
    names = ["typed_$(params[k][1])'" for k in needs]
    hyps = join(("($h : $(typing_text(ctx, params[k][1], contract_type(params[k][2]))))" for (h, k) in zip(names, needs)), " ")
    return Typing(isempty(hyps) ? "" : " " * hyps, isempty(names) ? "" : " " * join(names, " "), names)
end

function predicate_rules(io, name, binders, args, c, ty::Typing)
    for (field, public, display, target) in (("Holds", "$name $args", c.t, name),
                                             ("defined", c.total ? "True" : "$name.d $args", c.d, "$name.d"),
                                             ("Refutes", c.total ? "¬($name $args)" : "$name.f $args", c.f, "$name.f"))
        println(io, "@[simp] theorem $name.eval_$field $binders$(ty.hyps) : ($name.meaning $args).$field ↔ $public := by")
        if field == "Refutes" && c.total
            println(io, "  exact (Vjl.Contract.Outcome.refutes_total _ (($name.eval_defined $args$(ty.args)).mpr trivial)).trans ",
                    "(not_congr ($name.eval_Holds $args$(ty.args)))\n")
        else
            println(io, "  change ($name.meaning $args).$field ↔ $(paren(display))")
            println(io, "  unfold $name.meaning")
            println(io, "  vjl_contract_semantics\n")
        end
        if field == "Holds" || !c.total
            decision_rule(io, public, name, field, binders, args, ty, target)
        end
    end
end

function decision_rule(io, public, name, field, binders, args, ty::Typing, target)
    if isempty(ty.names)
        println(io, "instance $name.canDecide_$field $binders : Decidable ($public) :=\n",
                "  decidable_of_iff (($name.meaning $args).$field) ($name.eval_$field $args)\n")
    else
        println(io, "instance $name.canDecide_$field $binders : Decidable ($public) := by\n",
                "  unfold $target\n  exact $CONTRACT_DECISION\n")
    end
end

function domain_rule(io, name, binders, args, parts)
    parts === nothing && return
    c, body = parts
    println(io, "theorem $name.eq $binders (h : $(c.t)) : $name $args = $(body.lean) := by\n  rw [$name]; exact ite_eq_left h\n")
end

function value_rule(io, name, binders, args, body, ty::Typing)
    ok = isempty(body.defs) ? "True" : "$name.ok $args"
    println(io, "theorem $name.eval_defined $binders$(ty.hyps) : ($name.meaning $args).defined ↔ $ok := by")
    println(io, "  change ($name.meaning $args).defined ↔ $(paren(conjoin(body.defs)))")
    println(io, "  unfold $name.meaning")
    println(io, "  vjl_contract_value_domain\n")
    isempty(body.defs) || decision_rule(io, ok, name, "defined", binders, args, ty, "$name.ok")
    println(io, "@[simp] theorem $name.evaluation $binders$(ty.hyps) : $name.meaning $args = Vjl.Contract.Outcome.checked ($name $args) ($ok) := by")
    println(io, "  apply Vjl.Contract.Outcome.eq_of_fields")
    println(io, "  · exact $name.eval_defined $args$(ty.args)")
    println(io, "  · show ($name.meaning $args).value = $name $args")
    println(io, "    unfold $name.meaning $name")
    body.T === Bool && println(io, "    apply Vjl.Contract.Outcome.bool_eq_of_true")
    println(io, "    vjl_contract_semantics\n")
end

function recursive_rule(io, ctx, name, binders, args, packed, unpacked, types, has_ok, result_type, measure, params, needs, ty::Typing)
    ok(a) = has_ok ? "$name.ok $a = true" : "True"
    candidate(a) = "Vjl.Contract.Outcome.checked ($name $a) ($(ok(a)))"
    lambda = "(fun (argv' : $(rep(types))) => $name.measure $unpacked) (fun recur' argv' => $name.step recur' $unpacked)"
    components = packed_arguments("argv'", length(params))
    typing(a) = conjoin([typing_text(ctx, a[k], contract_type(params[k][2])) for k in needs])
    inner = isempty(needs) ? candidate(unpacked) :
        "(if $(typing(components)) then $(candidate(unpacked)) else Vjl.Contract.Outcome.recursive $lambda argv')"
    callee = "(fun (argv' : $(rep(types))) => if $name.measure $unpacked < $name.measure $args then $inner else Vjl.Contract.Outcome.checked default False)"
    println(io, "private theorem $name.step_eq $binders$(ty.hyps) : $name.step $callee $args = $(candidate(args)) := by")
    println(io, "  apply Vjl.Contract.Outcome.eq_of_fields")
    println(io, "  · change ($name.step $callee $args).defined ↔ $(paren(ok(args)))")
    has_ok && println(io, "    conv => rhs; rw [$name.ok]")
    println(io, "    unfold $name.step")
    println(io, "    simp only [$name.measure]")
    println(io, "    vjl_contract_semantics")
    println(io, "  · change ($name.step $callee $args).value = $name $args")
    println(io, "    conv => rhs; rw [$name]")
    println(io, "    unfold $name.step")
    result_type === Bool && println(io, "    apply Vjl.Contract.Outcome.bool_eq_of_true")
    println(io, "    simp only [$name.measure]")
    if result_type === Bool
        println(io, "    by_cases positive' : 0 < $(measure.lean) <;> vjl_contract_semantics_with positive'\n")
    else
        println(io, "    vjl_contract_semantics\n")
    end
    println(io, "@[simp] theorem $name.evaluation $binders$(ty.hyps) : $name.meaning $args = $(candidate(args)) := by")
    if isempty(needs)
        println(io, "  exact Vjl.Contract.Outcome.recursive_solution $lambda (fun argv' => $(candidate(unpacked))) ",
                "(fun argv' => $name.step_eq $unpacked) $packed\n")
    else
        m = length(needs)
        parts = m == 1 ? ["typed'"] : ["typed'" * ".2"^(i - 1) * (i == m ? "" : ".1") for i in 1:m]
        pack = m == 1 ? only(ty.names) : "⟨" * join(ty.names, ", ") * "⟩"
        println(io, "  exact Vjl.Contract.Outcome.recursive_solution_on (fun (argv' : $(rep(types))) => $(typing(components))) ",
                "$lambda (fun argv' => $(candidate(unpacked))) ",
                "(fun argv' typed' => $name.step_eq $unpacked $(join(parts, " "))) $packed $pack\n")
    end
end

function spec_definition!(env, spec::SpecFun, types, kind, parts = nothing)
    r = env.recursion
    if r !== nothing && r.key[1] === spec && r.key[2] == types && r.key[3] === kind
        if parts !== nothing
            for k in r.typed
                u = argument_typing(env, parts[k], types.parameters[k])
                u === nothing ? push!(r.failed, k) : union!(get!(Set{String}, r.uses, k), u)
            end
        end
        return env.ctx.specdefs[r.key]
    end
    canonical = spec_variant!(env, spec, types, kind, true)
    (isempty(canonical.needs) || env.exact || parts === nothing) && return canonical
    used = String[]
    for k in canonical.needs
        u = argument_typing(env, parts[k], types.parameters[k])
        u === nothing && return spec_variant!(env, spec, types, kind, false)
        append!(used, u)
    end
    union!(env.used, used)
    return canonical
end

function spec_variant!(env, spec::SpecFun, types, kind, typed::Bool)
    ctx = env.ctx
    spec in env.stack[1:end-1] && unsupported("$(spec.name) calls itself through another @spec function")
    key = (spec, types, kind, typed)
    haskey(ctx.specdefs, key) && return ctx.specdefs[key]
    rec = recursive(spec)
    rec && spec.decreases === nothing && unsupported("the recursive @spec function $(spec.name) needs a @decreases")
    base = spec_base_name(ctx, spec, types)
    name = kind === :cond ? base * (typed ? "" : ".exact") :
           rec ? spec_value_name(base, contract_type(inferred_type(getglobal(spec.mod, spec.name), types.parameters...)), typed) :
           ""
    params = [(something(lean_ident(string(p)), "a$i"), T) for (i, ((p, _), T)) in enumerate(zip(spec.params, types.parameters))]
    candidates = typed ? [k for (k, (_, T)) in enumerate(params) if typable(contract_type(T))] : Int[]
    function local_env(exact, typing = Int[])
        e = SpecEnv(ctx; scope = spec.mod, exact)
        e.stack = [env.stack; spec]
        e.self = name
        for (k, ((p, _), (n, T))) in enumerate(zip(spec.params, params))
            e.vars[p] = contract_variable(T, n)
            push!(e.deep, n)
            k in typing && (e.typed[n] = contract_type(T))
        end
        return e
    end
    needed(e, set) = [k for k in set if params[k][1] in e.used]
    allunique(first.(params)) || unsupported("$(spec.name): two parameters have the same name in Lean")
    union!(ctx.binders, first.(params))
    binders = join(("($n : $(named_rep(ctx, T)))" for (n, T) in params), " ")
    args = join((n for (n, _) in params), " ")
    io = IOBuffer()
    calls_itself(spec.domain, spec.name) && unsupported("the @requires of $(spec.name) calls $(spec.name)")
    signature = isempty(types.parameters) ? "noargs" : join(map(spec_argument_name, types.parameters), "__")
    if kind === :cond
        e = local_env(false, candidates)
        c, parts = spec_domain_cond(e, spec)
        needs = needed(e, candidates)
        ty = typing_of(ctx, params, needs)
        println(io, "def $name.meaning $binders : Vjl.Contract.Outcome Bool :=\n  Vjl.Contract.Expr.denote $(c.syntax)\n")
        println(io, "abbrev $name $binders : Prop :=\n  $(c.t)\n")
        if !c.total
            println(io, "abbrev $name.f $binders : Prop :=\n  $(c.f)\n")
            println(io, "abbrev $name.d $binders : Prop :=\n  $(c.d)\n")
        end
        predicate_rules(io, name, binders, args, c, ty)
        run_rule(io, name, binders, args, Bool, c.syntax)
        if parts !== nothing
            dc, b = parts
            println(io, "theorem $name.eq $binders (h : $(dc.t)) : $name $args ↔ $(b.t) :=\n  and_iff_right h\n")
        end
        plain = parts !== nothing && parts[1].total && parts[2].total
        ctx.specdefs[key] = SpecDef(name, Bool, !c.total, binders, args, false, kind, needs, plain)
    elseif !rec
        e = local_env(false, candidates)
        body, parts = spec_domain_value(e, spec)
        name = spec_value_name(base, body.T, typed)
        needs = needed(e, candidates)
        ty = typing_of(ctx, params, needs)
        println(io, "def $name.meaning $binders : Vjl.Contract.Outcome $(rep(body.T)) :=\n  Vjl.Contract.Expr.denote $(body.syntax)\n")
        println(io, "def $name $binders : $(named_rep(ctx, body.T)) :=\n  $(body.lean)\n")
        isempty(body.defs) || println(io, "abbrev $name.ok $binders : Prop :=\n  $(conjoin(body.defs))\n")
        value_rule(io, name, binders, args, body, ty)
        run_rule(io, name, binders, args, body.T, body.syntax)
        domain_rule(io, name, binders, args, parts)
        plain = parts !== nothing && parts[1].total && isempty(parts[2].defs)
        ctx.specdefs[key] = SpecDef(name, body.T, !isempty(body.defs), binders, args, false, kind, needs, plain)
    else
        T = contract_type(inferred_type(getglobal(spec.mod, spec.name), types.parameters...))
        total_measure(local_env(false), spec.decreases)
        measure = value(local_env(true), spec.decreases)
        isint(measure.T) || unsupported("the @decreases of $(spec.name) is not an integer")
        term_by = "termination_by Int.toNat $(measure.lean)"
        label = replace("`$(spec.decreases)` of $(spec.name)", '\\' => "\\\\", '"' => "\\\"", '\n' => "\\n", '\t' => "\\t")
        dec_by = "decreasing_by vjl_decreasing \"$label\""
        function closure(e, typing)
            needs = Set(needed(e, typing))
            grown = true
            while grown
                grown = false
                for k in collect(needs), n in get(e.recursion.uses, k, Set{String}())
                    j = findfirst(p -> p[1] == n, params)
                    j !== nothing && j in typing && !(j in needs) && (push!(needs, j); grown = true)
                end
            end
            return sort!(collect(needs))
        end
        function analyse(has_ok)
            typing = candidates
            while true
                ctx.specdefs[key] = SpecDef(name, T, has_ok, binders, args, true, kind, typing)
                e = local_env(false, typing)
                e.plain = has_ok
                e.recursion = SelfCall(key, typing, Set{Int}(), Dict{Int,Set{String}}())
                b, parts = spec_domain_value(e, spec)
                isempty(e.recursion.failed) && return b, closure(e, typing), typing, parts
                typing = setdiff(typing, e.recursion.failed)
            end
        end
        body0, needs0, typing0, parts0 = analyse(false)
        body0.T == T || unsupported("$(spec.name) returns $(body0.T) where Julia infers $T")
        has_ok = !isempty(body0.defs)
        body, needs, _, parts = has_ok ? analyse(true) : (body0, needs0, typing0, parts0)
        ctx.specdefs[key] = SpecDef(name, T, has_ok, binders, args, true, kind, needs)
        ty = typing_of(ctx, params, needs)
        packed = length(params) == 1 ? only(params)[1] : "(" * join(first.(params), ", ") * ")"
        unpacked = join(packed_arguments("argv'", length(params)), " ")
        println(io, "def $name.step (recur' : $(rep(types)) → Vjl.Contract.Outcome $(rep(T))) $binders : Vjl.Contract.Outcome $(rep(T)) :=\n  Vjl.Contract.Expr.denote $(body.syntax)\n")
        println(io, "def $name.measure $binders : Nat := (Vjl.Contract.Expr.denote $(measure.syntax)).value.toNat\n")
        println(io, "def $name.meaning $binders : Vjl.Contract.Outcome $(rep(T)) :=\n  Vjl.Contract.Outcome.recursive ",
                "(fun (argv' : $(rep(types))) => $name.measure $unpacked) ",
                "(fun recur' argv' => $name.step recur' $unpacked) $packed\n")
        has_ok && println(io, "mutual\n")
        println(io, "def $name $binders : $(named_rep(ctx, T)) :=\n  $(body.lean)\n$term_by\n$dec_by\n")
        if has_ok
            println(io, "def $name.ok $binders : Bool :=\n  decide ($(conjoin(body.defs)))\n$term_by\n$dec_by\n")
            println(io, "end\n")
            println(io, "attribute [grind] $name $name.ok\n")
        else
            println(io, "attribute [grind] $name\n")
        end
        recursive_rule(io, ctx, name, binders, args, packed, unpacked, types, has_ok, T, measure, params, needs, ty)
        domain_rule(io, name, binders, args, parts)
        recursive_run_rule(io, name, binders, args, packed, unpacked, types, T, retarget(SelfRun(name), body).syntax)
    end
    push!(ctx.specdef_text, "def $name.signature : String := \"$signature\"\n\n" * String(take!(io)))
    return ctx.specdefs[key]
end

function comparison(env, op, a::Term, b::Term)
    rel = get(RELATIONS, op, nothing)
    rel === nothing && unsupported("$op in a comparison chain")
    builtin_name(env, op)
    A, B = a.T, b.T
    if real_arithmetic(a, b)
        x, y = math_real(env, a), math_real(env, b)
        return predicate(:realComparison, real_term(env, op, [x, y], Bool))
    elseif A === Float64 && B === Float64
        require_base_method(getglobal(Base, op), A, B)
        return predicate(:floatComparison, op, a, b)
    elseif isint(A) && isint(B)
    elseif op in (:(==), :(!=), :≠) && A == B
        readable(env, a)
        readable(env, b)
        holds_float(A) && unsupported("$op on $A, which Julia decides by floating-point comparison")
        julia_eq(A) || unsupported("$op on $A, which Julia does not decide by comparing contents")
    else
        unsupported("$op between $A and $B in a contract")
    end
    require_base_method(getglobal(Base, op), A, B)
    return predicate(:comparison, op, a, b)
end

function quantifier(env, which, args)
    if length(args) == 1 && args[1] isa Expr && args[1].head === :generator
        body, spec = generator_parts(args[1])
    elseif length(args) == 2 && args[1] isa Expr && args[1].head === :->
        lam = args[1]
        var = lam.args[1]
        var isa Symbol || unsupported("a function of one variable in $which")
        body = tail_value(lam.args[2])
        spec = Expr(:(=), var, args[2])
    else
        unsupported("$which: write `$which(k -> P, xs)` or `$which(P for k in xs)`")
    end
    var, iter = binder(spec)
    if iter isa Expr && iter.head === :call && first(iter.args) === :closedinterval
        return real_quantifier(env, which, var, iter, body)
    end
    dom = domain(env, iter)
    k, j = fresh(env, var), fresh(env, var)
    start = length(env.binders)
    p = with_var(e -> cond(e, body), env, var, dom, k)
    earlier = Dict(k => j)
    for b in env.binders[start+1:end]
        earlier[b] = fresh(env, b.source)
    end
    return predicate(:quantifier, which, dom, k, j, p, earlier)
end

function cond(env::SpecEnv, ex)::Cond
    c = cond_raw(env, ex)
    (env.exact || c.total) && return predicate(:total, c)
    return c
end

function cond_raw(env::SpecEnv, ex)::Cond
    ex isa Bool && return predicate(:boolean, ex)
    if ex isa Expr
        h = ex.head
        if h === :&&
            a = cond(env, ex.args[1])
            b = with_guard(() -> cond(env, ex.args[2]), env, a)
            return predicate(:andThen, a, b)
        elseif h === :||
            a = cond(env, ex.args[1])
            b = with_guard(() -> cond(env, ex.args[2]), env, a; negated = true)
            return predicate(:orElse, a, b)
        elseif h in (:if, :elseif)
            return conditional(env, ex, cond)
        elseif h === :comparison
            parts = ex.args
            terms = [value(env, parts[i]) for i in 1:2:length(parts)]
            cs = [comparison(env, parts[i+1], terms[(i+1)÷2], terms[(i+1)÷2+1]) for i in 1:2:length(parts)-2]
            return foldl((a, b) -> predicate(:andThen, a, b), cs)
        elseif h === :block
            return contract_block(env, ex.args, cond)
        elseif h === :call
            f = ex.args[1]
            args = ex.args[2:end]
            builtin_name(env, f)
            if f === :! && length(args) == 1
                c = cond(env, args[1])
                return predicate(:not, c)
            elseif haskey(RELATIONS, f) && length(args) == 2
                return comparison(env, f, value(env, args[1]), value(env, args[2]))
            elseif f in (:in, :∈, :∉) && length(args) == 2
                c = membership(env, f, value(env, args[1]), args[2])
                return f === :∉ ? predicate(:not, c) : c
            elseif f in (:(===), :(!==), :isnothing) && length(args) == (f === :isnothing ? 1 : 2)
                x, y = f === :isnothing ? (args[1], :nothing) : (args[1], args[2])
                is_nothing(env, x) && ((x, y) = (y, x))
                parts = is_nothing(env, y) ? findfirst_parts(env, x) : nothing
                parts === nothing && unsupported("the call `$ex` in a contract")
                c = quantifier(env, :any, [parts...])
                return f === :(!==) ? c : predicate(:not, c)
            elseif f === :isempty && length(args) == 1
                v = value(env, args[1])
                if dict_type(v.T)
                    require_base_method(isempty, v.T)
                    return comparison(env, :(==), term(Int64, :vocabulary, :dict_length, [v], false), term(Int64, :integer, 0, true))
                end
                v.T isa DataType && v.T <: Vector || unsupported("isempty of $(v.T)")
                require_base_method(isempty, v.T)
                require_base_method(length, v.T)
                return predicate(:isempty, v)
            elseif f in (:iszero, :iseven, :isodd) && length(args) == 1
                a = value(env, args[1])
                isint(a.T) || unsupported("$f of $(a.T)")
                return predicate(:parity, f, a)
            elseif f in (:all, :any)
                return quantifier(env, f, args)
            elseif f in COND_HEADS
                unsupported("the call `$ex` in a contract")
            elseif !(f in READ_BY_NAME) && (binding = named_constant(env, f)) !== nothing && something(binding) isa Function &&
                   !vocabulary(something(binding))
                c = spec_cond(env, f, something(binding), args)
                c === nothing || return c
            end
        end
    end
    return truth(env, value(env, ex))
end

function membership(env, op, x::Term, coll)
    if coll isa Expr && coll.head === :call && coll.args[1] === :(:) && length(coll.args) == 3
        isint(x.T) || unsupported("`in` a range with a $(x.T)")
        r = domain(env, coll)
        require_base_method(getglobal(Base, op), x.T, UnitRange{r.T})
        return predicate(:rangeMember, x, r)
    end
    v = value(env, coll)
    v.T isa DataType && v.T <: Vector || unsupported("`in` a $(v.T)")
    require_base_method(in, x.T, v.T)
    op === :∉ && require_base_method(∉, x.T, v.T)
    require_array_iteration(v.T)
    E = eltype(v.T)
    (isint(E) && isint(x.T)) || E == x.T || unsupported("`in` between $(x.T) and $(v.T)")
    holds_float(E) && unsupported("`in` a $(v.T), which Julia decides by floating-point comparison")
    isint(E) || julia_eq(E) || unsupported("`in` a $(v.T), which Julia does not decide by comparing contents")
    return predicate(:member, x, v)
end

function truth(env, t::Term)
    t.T === Bool || unsupported("a contract must be a Bool, not a $(t.T)")
    return predicate(:truth, t)
end

projected(c::Cond, projection) = projection === :t ? c.t : projection === :f ? c.f : c.d

function contract_meaning(c::Cond, projection)
    field = projection === :t ? "Holds" : projection === :f ? "Refutes" : "defined"
    return "((Vjl.Contract.Expr.denote $(c.syntax)).$field)"
end

function contract_presentation(c::Cond, projection)
    display, meaning = projected(c, projection), contract_meaning(c, projection)
    display == meaning && return meaning
    return "(Vjl.Contract.present $meaning $(paren(display)) (by vjl_contract_semantics))"
end

agreement(c::Cond, projection) =
    projected(c, projection) == contract_meaning(c, projection) ? "Iff.rfl" : "(by vjl_contract_semantics)"

function contract_prop(env, ex)
    empty!(env.used)
    c = in_scope(() -> cond(env, ex), env)
    return env.exact || !isempty(env.used) ? c.t : contract_presentation(c, :t)
end

struct ContractText
    call::String
    meaning::String
    agree::String
    typing::Union{Nothing,String}
end

function contract_text(io::IO, env, name, binders, exs; projection = :t)
    conds = Cond[]
    used = Set{String}()
    for ex in exs
        empty!(env.used)
        push!(conds, in_scope(() -> cond(env, ex), env))
        union!(used, env.used)
    end
    binders = record_binders(env, binders)
    params = join(binders, " ")
    args = join(binder_names(binders), " ")
    at(n) = isempty(args) ? n : "$n $args"
    if env.exact || isempty(used)
        body = env.exact ? conj([paren(projected(c, projection)) for c in conds]) :
                           conj([paren(contract_presentation(c, projection)) for c in conds])
        println(io, "@[vjl_simp] def $name $params : Prop :=\n  $body\n")
        return ContractText(at(name), "", "", nothing)
    end
    typing = conjoin([typing_text(env.ctx, n, env.typed[n]) for n in sort!(collect(used))])
    println(io, "@[vjl_simp] def $name $params : Prop :=\n  $(conj([paren(projected(c, projection)) for c in conds]))\n")
    println(io, "def $name.meaning $params : Prop :=\n  $(conj([contract_meaning(c, projection) for c in conds]))\n")
    proofs = [agreement(c, projection) for c in conds]
    proof = foldr((p, acc) -> "(and_congr $p $acc)", proofs[1:end-1]; init = proofs[end])
    println(io, "theorem $name.agree $params (typed' : $typing) : $(at("$name.meaning")) ↔ $(at(name)) := by\n",
            "  unfold $name.meaning $name\n  exact $proof\n")
    return ContractText(at(name), at("$name.meaning"), at("$name.agree"), typing)
end

function record_binders(env, binders)
    types = Dict{String,Any}()
    for t in Iterators.flatten((values(env.vars), values(env.olds)))
        t.operation isa ContractOperation{:variable} && (types[first(t.operation.operands)] = t.T)
    end
    return map(binders) do b
        T = get(types, b.name, nothing)
        named = T === nothing ? nothing : record_name(env.ctx, T)
        named === nothing ? b : Binder(b.name, named)
    end
end

function typed_contract(conds, t::ContractText)
    t.typing === nothing && return [conds; t.call]
    views = isempty(conds) ? "True" : conj(conds)
    return ["∃ (views' : $views), Vjl.Contract.present ($(t.meaning)) ($(t.call)) ($(t.agree) (by vjl_typed))"]
end

function total_measure(env, ex)
    exact = env.exact
    env.exact = false
    t = try
        value(env, ex)
    finally
        env.exact = exact
    end
    isempty(t.defs) || unsupported("a @decreases term that can be undefined: $ex")
end

function measure_term(env, ex)
    total_measure(env, ex)
    t = value(env, ex)
    isint(t.T) || unsupported("a @decreases term of type $(t.T)")
    return "Int.toNat $(t.lean)"
end

measure_terms(env, ex) =
    ex isa Expr && ex.head === :tuple ? [measure_term(env, e) for e in ex.args] : [measure_term(env, ex)]

function free_symbols(ex, bound = Set{Symbol}(), out = Set{Symbol}())
    if ex isa Symbol
        ex in bound || push!(out, ex)
    elseif ex isa Expr
        if ex.head === :->
            vars = ex.args[1] isa Symbol ? [ex.args[1]] : Symbol[a for a in ex.args[1].args if a isa Symbol]
            free_symbols(ex.args[2], union(bound, vars), out)
        elseif ex.head === :generator
            vars = Symbol[]
            for spec in ex.args[2:end]
                if spec isa Expr && spec.head === :(=)
                    free_symbols(spec.args[2], bound, out)
                    spec.args[1] isa Symbol && push!(vars, spec.args[1])
                end
            end
            free_symbols(ex.args[1], union(bound, vars), out)
        elseif ex.head === :call
            foreach(a -> free_symbols(a, bound, out), ex.args[2:end])
        elseif ex.head === :.
            free_symbols(ex.args[1], bound, out)
        else
            foreach(a -> free_symbols(a, bound, out), ex.args)
        end
    end
    return out
end
