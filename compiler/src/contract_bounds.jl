# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Bounds
    lo::Union{Nothing,BigInt}
    hi::Union{Nothing,BigInt}
    used::Vector{String}
end

const UNBOUNDED = Bounds(nothing, nothing, String[])

point_bounds(v) = Bounds(big(v), big(v), String[])
type_bounds(@nospecialize(T), used = String[]) = isfixed(T) ? Bounds(big(typemin(T)), big(typemax(T)), used) : UNBOUNDED

side(f, a, b) = a === nothing || b === nothing ? nothing : f(a, b)

tighter(f, a, b) = a === nothing ? b : b === nothing ? a : f(a, b)

meet(a::Bounds, b::Bounds) = Bounds(tighter(max, a.lo, b.lo), tighter(min, a.hi, b.hi), [a.used; b.used])
hull(a::Bounds, b::Bounds) = Bounds(side(min, a.lo, b.lo), side(max, a.hi, b.hi), [a.used; b.used])

within(b::Bounds, lo, hi) = (lo === nothing || (b.lo !== nothing && lo <= b.lo)) && (hi === nothing || (b.hi !== nothing && b.hi <= hi))

function constant_value(t::Term)
    op = unalias(t).operation
    op isa Union{ContractOperation{:integer},ContractOperation{:foldedInteger}} && return big(first(op.operands))
    if op isa ContractOperation{:integerLimit}
        T = unalias(t).T
        return big(first(op.operands) === :min ? typemin(T) : typemax(T))
    end
    return nothing
end

variable_name(t::Term) = (op = unalias(t).operation; op isa ContractOperation{:variable} ? string(first(op.operands)) : nothing)

function typed_path(env, t::Term, typing)
    typing || return nothing
    op = unalias(t).operation
    if op isa ContractOperation{:variable}
        name = string(first(op.operands))
        return haskey(env.typed, name) ? [name] : nothing
    elseif op isa Union{ContractOperation{:index},ContractOperation{:field}}
        return typed_path(env, first(op.operands), typing)
    end
    return nothing
end

function quotient_bounds(op, a::Bounds, k::BigInt)
    k > 0 || return UNBOUNDED
    if op === :mod
        within(a, 0, k - 1) && return a
        return Bounds(big(0), k - 1, a.used)
    elseif op === :rem
        a.lo !== nothing && a.lo >= 0 && return Bounds(big(0), a.hi === nothing ? k - 1 : min(a.hi, k - 1), a.used)
        return Bounds(1 - k, k - 1, a.used)
    elseif op === :fld
        return Bounds(a.lo === nothing ? nothing : fld(a.lo, k), a.hi === nothing ? nothing : fld(a.hi, k), a.used)
    elseif op === :div
        return Bounds(a.lo === nothing ? nothing : div(a.lo, k), a.hi === nothing ? nothing : div(a.hi, k), a.used)
    end
    return UNBOUNDED
end

function element_bounds(env, v::Term, typing)
    used = typed_path(env, v, typing)
    used !== nothing && v.T isa DataType && v.T <: Vector && isfixed(eltype(v.T)) && return type_bounds(eltype(v.T), used)
    return UNBOUNDED
end

const ANNOTATIONS = Dict{Symbol,Tuple}(
    :index => (3, 4), :intBinary => (4, 5, 6), :convert => (2, 3), :bitwise => (4, 5, 6), :slice => (3, 4),
    :specCall => (4, 5, 6), :vocabulary => (3,), :if => (4,), :domain => (3,), :truthValue => (2,), :dimension => (3,),
    :matrixGet => (4,), :generator => (5,), :list => (2, 3, 4), :product => (2, 3, 4), :concat => (2, 3, 4))

same_atom(a, b) = same_source(a, b)
same_atom(a::T, b::T) where {T<:Union{Tuple,AbstractVector}} =
    length(a) == length(b) && all(same_atom(x, y) for (x, y) in zip(a, b))
same_atom(a::Cond, b::Cond) = a === b || same_operation(a.operation, b.operation)
same_atom(a::Domain, b::Domain) =
    a.T === b.T && same_atom(a.first, b.first) && same_atom(a.last, b.last) && same_atom(a.values, b.values)

function same_atom(a::Term, b::Term)
    a, b = unalias(a), unalias(b)
    return a === b || (a.T === b.T && same_operation(a.operation, b.operation))
end

same_operation(a::ContractOperation, b::ContractOperation) = false

function same_operation(a::ContractOperation{K}, b::ContractOperation{K}) where K
    skip = get(ANNOTATIONS, K, ())
    xs, ys = a.operands, b.operands
    length(xs) == length(ys) || return false
    return all(k -> k in skip || same_atom(xs[k], ys[k]), eachindex(xs))
end

struct Linear
    atoms::Vector{Term}
    coefs::Vector{BigInt}
    constant::BigInt
end

struct Fact
    form::Linear
    nonzero::Bool
end

constant_form(c) = Linear(Term[], BigInt[], big(c))
atom_form(t::Term) = Linear([t], [big(1)], big(0))

function add_form(x::Linear, y::Linear, k = 1)
    atoms, coefs = copy(x.atoms), copy(x.coefs)
    for (a, c) in zip(y.atoms, y.coefs)
        i = findfirst(b -> same_atom(a, b), atoms)
        if i === nothing
            push!(atoms, a)
            push!(coefs, k * c)
        else
            coefs[i] += k * c
        end
    end
    keep = findall(!iszero, coefs)
    return Linear(atoms[keep], coefs[keep], x.constant + k * y.constant)
end

scale_form(x::Linear, k) = iszero(k) ? constant_form(0) : Linear(x.atoms, big(k) .* x.coefs, big(k) * x.constant)

function linear(t::Term)
    t = unalias(t)
    c = constant_value(t)
    c === nothing || return constant_form(c)
    op = t.operation
    if op isa ContractOperation{:intBinary}
        kind, a, b = op.operands
        kind === :add && return add_form(linear(a), linear(b))
        kind === :sub && return add_form(linear(a), linear(b), -1)
        if kind === :mul
            ka, kb = constant_value(a), constant_value(b)
            kb === nothing || return scale_form(linear(a), kb)
            ka === nothing || return scale_form(linear(b), ka)
        end
    elseif op isa ContractOperation{:intUnary} && first(op.operands) === :neg
        return scale_form(linear(op.operands[2]), -1)
    elseif op isa Union{ContractOperation{:asBig},ContractOperation{:convert}}
        return linear(first(op.operands))
    end
    return atom_form(t)
end

difference(a::Term, b::Term) = add_form(linear(a), linear(b), -1)

function relation_facts(rel, a::Term, b::Term)
    isint(a.T) && isint(b.T) || return Fact[]
    x = difference(a, b)
    rel === :< && return [Fact(add_form(x, constant_form(1)), false)]
    rel in (:<=, :≤) && return [Fact(x, false)]
    rel === :> && return [Fact(add_form(scale_form(x, -1), constant_form(1)), false)]
    rel in (:>=, :≥) && return [Fact(scale_form(x, -1), false)]
    rel === :(==) && return [Fact(x, false), Fact(scale_form(x, -1), false)]
    rel in (:(!=), :≠) && return [Fact(x, true)]
    return Fact[]
end

const NEGATED = Dict(:< => :>=, :<= => :>, :≤ => :>, :> => :<=, :>= => :<, :≥ => :<, :(==) => :(!=),
                     :(!=) => :(==), :≠ => :(==))

zero_term() = term(Int64, :integer, 0, true)

function condition_facts!(out, c::Cond, positive::Bool)
    op = c.operation
    if op isa ContractOperation{:total}
        condition_facts!(out, only(op.operands), positive)
    elseif op isa ContractOperation{:not}
        condition_facts!(out, only(op.operands), !positive)
    elseif op isa ContractOperation{:andThen} && positive
        foreach(x -> condition_facts!(out, x, true), op.operands)
    elseif op isa ContractOperation{:orElse} && !positive
        foreach(x -> condition_facts!(out, x, false), op.operands)
    elseif op isa ContractOperation{:comparison}
        rel, a, b = op.operands
        positive || (rel = get(NEGATED, rel, nothing))
        rel === nothing || append!(out, relation_facts(rel, a, b))
    elseif op isa ContractOperation{:rangeMember} && positive
        x, r = op.operands
        append!(out, relation_facts(:<=, r.first, x), relation_facts(:<=, x, r.last))
    elseif op isa ContractOperation{:isempty}
        append!(out, relation_facts(positive ? :(==) : :(!=), term(Int64, :length, only(op.operands)), zero_term()))
    elseif op isa ContractOperation{:parity} && first(op.operands) === :iszero
        append!(out, relation_facts(positive ? :(==) : :(!=), op.operands[2], zero_term()))
    end
    return out
end

function required!(env, facts)
    env.exact || env.plain || append!(env.facts, facts)
    return nothing
end

range_facts(t::Term, lo, hi) =
    [lo === nothing ? Fact[] : [Fact(add_form(constant_form(lo), linear(t), -1), false)];
     hi === nothing ? Fact[] : [Fact(add_form(linear(t), constant_form(hi), -1), false)]]

function in_scope(f, env)
    count = length(env.facts)
    try
        return f()
    finally
        resize!(env.facts, count)
    end
end

function without_required(f, env, known)
    required = env.facts[known+1:end]
    resize!(env.facts, known)
    try
        return f()
    finally
        resize!(env.facts, known)
        append!(env.facts, required)
    end
end

function with_guard(f, env, c::Cond; negated = false)
    in_scope(env) do
        env.plain || condition_facts!(env.facts, c, !negated)
        f()
    end
end

const DEPTH = 2
const FAR = Int128(2)^100
const INF = typemax(Int128)

small(x::BigInt) = abs(x) < FAR

function atom_interval(env, t::Term, typing::Bool, depth::Int)
    op = t.operation
    if op isa Union{ContractOperation{:variable},ContractOperation{:index},ContractOperation{:field}}
        used = typed_path(env, t, typing)
        return used !== nothing && isfixed(t.T) ? type_bounds(t.T, used) : UNBOUNDED
    elseif op isa ContractOperation{:length} || op isa ContractOperation{:strLength}
        return Bounds(big(0), nothing, String[])
    end
    depth >= DEPTH && return UNBOUNDED
    if op isa ContractOperation{:intBinary}
        kind, a, b = op.operands
        if kind in (:div, :rem, :fld, :mod)
            k = constant_value(b)
            k === nothing || return quotient_bounds(kind, interval(env, a, typing, depth + 1), k)
        elseif kind === :min
            x, y = interval(env, a, typing, depth + 1), interval(env, b, typing, depth + 1)
            return Bounds(side(min, x.lo, y.lo), tighter(min, x.hi, y.hi), [x.used; y.used])
        elseif kind === :max
            x, y = interval(env, a, typing, depth + 1), interval(env, b, typing, depth + 1)
            return Bounds(tighter(max, x.lo, y.lo), side(max, x.hi, y.hi), [x.used; y.used])
        elseif kind === :pow
            k = constant_value(a)
            k !== nothing && k >= 1 && return Bounds(big(1), nothing, String[])
        end
        return UNBOUNDED
    elseif op isa ContractOperation{:intUnary}
        x = interval(env, op.operands[2], typing, depth + 1)
        x.lo !== nothing && x.lo >= 0 && return x
        x.hi !== nothing && x.hi <= 0 && return Bounds(-x.hi, x.lo === nothing ? nothing : -x.lo, x.used)
        return Bounds(big(0), side(max, x.lo === nothing ? nothing : -x.lo, x.hi), x.used)
    elseif op isa ContractOperation{:bitwise}
        isfixed(t.T) || return UNBOUNDED
        kind, a, b = op.operands
        if kind === :and
            for m in (b, a)
                k = constant_value(m)
                k !== nothing && 0 <= k <= typemax(t.T) && return Bounds(big(0), k, String[])
            end
        end
        return type_bounds(t.T)
    elseif op isa ContractOperation{:complement}
        return type_bounds(t.T)
    elseif op isa ContractOperation{:if}
        c, a, b = op.operands
        x = with_guard(() -> interval(env, a, typing, depth + 1), env, c)
        y = with_guard(() -> interval(env, b, typing, depth + 1), env, c; negated = true)
        return hull(x, y)
    elseif op isa ContractOperation{:let}
        return interval(env, op.operands[2], typing, depth + 1)
    elseif op isa ContractOperation{:vocabulary}
        which, parts, _ = op.operands
        which === :bit && return Bounds(big(0), big(1), String[])
        if which in (:lsb_bits, :msb_bits)
            k = constant_value(parts[3])
            return Bounds(big(0), k !== nothing && k <= 63 ? big(2)^max(k, 0) - 1 : nothing, String[])
        end
        if which in (:bits, :reverse_bits)
            k = constant_value(last(parts))
            return Bounds(big(0), k !== nothing && 0 <= k <= 63 ? big(2)^k - 1 : nothing, String[])
        end
        which === :popcount && return Bounds(big(0), nothing, String[])
    end
    return UNBOUNDED
end

struct Closure
    atoms::Vector{Term}
    dist::Matrix{Int128}
    used::Vector{String}
end

function node(atoms, a::Term)
    i = findfirst(b -> same_atom(a, b), atoms)
    return i === nothing ? 0 : i + 1
end

function bound_facts(a::Term)
    op = unalias(a).operation
    op isa ContractOperation{:intBinary} || return Fact[]
    kind = op.operands[1]
    kind in (:min, :max) || return Fact[]
    s = kind === :min ? 1 : -1
    return [Fact(scale_form(add_form(atom_form(a), linear(x), -1), s), false) for x in op.operands[2:3]]
end

function relevant_facts(env, atoms::Vector{Term})
    pool = copy(env.facts)
    chosen = Fact[]
    taken = falses(length(pool))
    seen = 0
    grown = true
    while grown
        grown = false
        while seen < length(atoms)
            seen += 1
            extra = bound_facts(atoms[seen])
            append!(pool, extra)
            append!(taken, falses(length(extra)))
        end
        for (k, f) in enumerate(pool)
            taken[k] && continue
            any(a -> node(atoms, a) != 0, f.form.atoms) || continue
            taken[k] = true
            push!(chosen, f)
            for a in f.form.atoms
                node(atoms, a) == 0 && push!(atoms, a)
            end
            grown = true
        end
    end
    return chosen
end

function edge!(d, u, v, w::BigInt)
    small(w) || return
    d[u, v] = min(d[u, v], Int128(w))
end

function fact_edges!(d, atoms, f::Linear)
    n = length(f.atoms)
    if n == 1
        c, k = f.coefs[1], f.constant
        x = node(atoms, f.atoms[1])
        c > 0 ? edge!(d, 1, x, fld(-k, c)) : edge!(d, x, 1, -cld(-k, c))
    elseif n == 2 && f.coefs[1] == -f.coefs[2]
        c = abs(f.coefs[1])
        x, y = node(atoms, f.atoms[1]), node(atoms, f.atoms[2])
        f.coefs[1] < 0 && ((x, y) = (y, x))
        edge!(d, y, x, fld(-f.constant, c))
    end
end

function close!(d)
    n = size(d, 1)
    for k in 1:n, i in 1:n
        d[i, k] == INF && continue
        for j in 1:n
            d[k, j] == INF && continue
            s = d[i, k] + d[k, j]
            s < d[i, j] && (d[i, j] = s)
        end
    end
    return d
end

function closure(env, query::Vector{Term}, typing::Bool, depth::Int)
    atoms = Term[]
    for a in query
        node(atoms, a) == 0 && push!(atoms, a)
    end
    facts = relevant_facts(env, atoms)
    n = length(atoms) + 1
    d = fill(INF, n, n)
    for i in 1:n
        d[i, i] = 0
    end
    used = String[]
    for (i, a) in enumerate(atoms)
        b = atom_interval(env, a, typing, depth)
        append!(used, b.used)
        b.hi === nothing || edge!(d, 1, i + 1, b.hi)
        b.lo === nothing || edge!(d, i + 1, 1, -b.lo)
    end
    for f in facts
        f.nonzero || fact_edges!(d, atoms, f.form)
    end
    close!(d)
    c = Closure(atoms, d, used)
    extra = false
    for f in facts
        f.nonzero || continue
        length(f.form.atoms) <= 2 || continue
        if form_max(c, scale_form(f.form, -1)) <= 0
            fact_edges!(d, atoms, add_form(scale_form(f.form, -1), constant_form(1)))
            extra = true
        elseif form_max(c, f.form) <= 0
            fact_edges!(d, atoms, add_form(f.form, constant_form(1)))
            extra = true
        end
    end
    extra && close!(d)
    return c, facts
end

function atom_max(c::Closure, a::Term, coef::BigInt)
    i = node(c.atoms, a)
    i == 0 && return nothing
    w = coef > 0 ? c.dist[1, i] : c.dist[i, 1]
    w == INF && return nothing
    return abs(coef) * big(w)
end

function form_max(c::Closure, f::Linear)
    n = length(f.atoms)
    n == 0 && return f.constant
    if n == 2 && f.coefs[1] == -f.coefs[2]
        x, y = node(c.atoms, f.atoms[1]), node(c.atoms, f.atoms[2])
        if x != 0 && y != 0
            f.coefs[1] < 0 && ((x, y) = (y, x))
            w = c.dist[y, x]
            w == INF || return abs(f.coefs[1]) * big(w) + f.constant
        end
    end
    total = f.constant
    for (a, k) in zip(f.atoms, f.coefs)
        m = atom_max(c, a, k)
        m === nothing && return big(2)^200
        total += m
    end
    return total
end

function interval(env, t::Term, typing::Bool, depth::Int = 0)
    isint(t.T) || return UNBOUNDED
    f = linear(t)
    isempty(f.atoms) && return point_bounds(f.constant)
    c, _ = closure(env, copy(f.atoms), typing, depth)
    hi = form_max(c, f)
    lo = form_max(c, scale_form(f, -1))
    return Bounds(lo >= big(2)^199 ? nothing : -lo, hi >= big(2)^199 ? nothing : hi, c.used)
end

bounds(env, t::Term, typing::Bool) = interval(env, t, typing)

function entails(env, forms::Vector{Linear}, typing::Bool)
    atoms = Term[]
    for f in forms, a in f.atoms
        node(atoms, a) == 0 && push!(atoms, a)
    end
    c, facts = closure(env, atoms, typing, 0)
    known = [f.form for f in facts if !f.nonzero]
    length(known) > 40 && (known = known[1:40])
    return all(f -> derivable(c, f, known), forms) ? c.used : nothing
end

function derivable(c::Closure, f::Linear, known::Vector{Linear})
    form_max(c, f) <= 0 && return true
    for (i, g) in enumerate(known)
        r = add_form(f, g, -1)
        form_max(c, r) <= 0 && return true
        for h in known[i+1:end]
            form_max(c, add_form(r, h, -1)) <= 0 && return true
        end
    end
    return false
end

function holds_all(env, forms::Vector{Linear})
    env.exact && return true
    isempty(forms) && return true
    entails(env, forms, false) === nothing || return true
    used = entails(env, forms, true)
    used === nothing && return false
    union!(env.used, used)
    return true
end

holds_le(env, f::Linear) = holds_all(env, [f])

range_forms(t::Term, lo, hi) =
    Linear[(lo === nothing ? Linear[] : [add_form(constant_form(lo), linear(t), -1)]);
           (hi === nothing ? Linear[] : [add_form(linear(t), constant_form(hi), -1)])]

guaranteed(env, t::Term, lo, hi) = holds_all(env, range_forms(t, lo, hi))

fits(env, t::Term, @nospecialize(T)) = isfixed(T) ? guaranteed(env, t, typemin(T), typemax(T)) : true

function nonzero(env, t::Term)
    env.exact && return true
    f = linear(t)
    isempty(f.atoms) && return !iszero(f.constant)
    for g in env.facts
        g.nonzero || continue
        any(s -> (x = add_form(g.form, f, s); isempty(x.atoms) && iszero(x.constant)), (-1, 1)) && return true
    end
    return holds_le(env, add_form(scale_form(f, -1), constant_form(1))) || holds_le(env, add_form(f, constant_form(1)))
end

function elements_fit(env, v::Term, @nospecialize(E))
    isfixed(E) || return true
    env.exact && return true
    b = element_bounds(env, v, true)
    within(b, typemin(E), typemax(E)) || return false
    union!(env.used, b.used)
    return true
end

function entailed_range(env, t::Term, lo, hi)
    forms = range_forms(t, lo, hi)
    entails(env, forms, false) === nothing || return String[]
    return entails(env, forms, true)
end
