# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct ContractOperation{K,Operands<:Tuple}
    operands::Operands
end

ContractOperation{K}(operands::A) where {K,A<:Tuple} = ContractOperation{K,A}(operands)

struct ValueForm
    lean::String
    defs::Vector{String}
    syntax::String
end

struct PredicateForm
    t::String
    f::String
    total::Bool
    d::String
    syntax::String
end

struct Term
    T::Type
    operation::ContractOperation
    form::Base.RefValue{ValueForm}
end

struct Cond
    operation::ContractOperation
    form::Base.RefValue{PredicateForm}
end

struct Domain
    first::Term
    last::Term
    T::Type
    values::Union{Nothing,Term}
    checks::Tuple{Bool,Bool}
end

Domain(first::Term, last::Term, @nospecialize(T), values) = Domain(first, last, T, values, (true, true))

struct ContractBinder
    source::Symbol
    name::String
end

Base.print(io::IO, b::ContractBinder) = print(io, b.name)

term(T, op::Symbol, args...) = Term(T, ContractOperation{op}(args), Ref{ValueForm}())
contract_variable(T, name) = term(T, :variable, name)
predicate(op::Symbol, args...) = Cond(ContractOperation{op}(args), Ref{PredicateForm}())

rename_binders(names, x) = x
rename_binders(names, b::ContractBinder) = get(names, b, b)
rename_binders(names, xs::Union{Tuple,AbstractVector}) = map(x -> rename_binders(names, x), xs)
rename_binders(names, bs::Dict{ContractBinder,ContractBinder}) =
    Dict(rename_binders(names, k) => rename_binders(names, v) for (k, v) in bs)
rename_binders(names, op::ContractOperation{K}) where K = ContractOperation{K}(rename_binders(names, op.operands))
rename_binders(names, t::Term) = Term(t.T, rename_binders(names, t.operation), Ref{ValueForm}())
rename_binders(names, c::Cond) = Cond(rename_binders(names, c.operation), Ref{PredicateForm}())
rename_binders(names, d::Domain) =
    Domain(rename_binders(names, d.first), rename_binders(names, d.last), d.T, rename_binders(names, d.values), d.checks)

same_source(a, b) = isequal(a, b)
same_source(a::T, b::T) where {T<:Union{Tuple,AbstractVector}} =
    length(a) == length(b) && all(same_source(x, y) for (x, y) in zip(a, b))
same_source(a::ContractOperation{K}, b::ContractOperation{K}) where K = same_source(a.operands, b.operands)
same_source(a::Term, b::Term) = a === b || (a.T === b.T && same_source(a.operation, b.operation))
same_source(a::Cond, b::Cond) = a === b || same_source(a.operation, b.operation)
same_source(a::Domain, b::Domain) =
    a.T === b.T && same_source(a.first, b.first) && same_source(a.last, b.last) && same_source(a.values, b.values)

unalias(t::Term) = t.operation isa ContractOperation{:local} ? unalias(first(t.operation.operands)) : t

function projection(x::Union{Term,Cond})
    cached = getfield(x, :form)
    isassigned(cached) || (cached[] = render_operation(x, getfield(x, :operation)))
    return cached[]
end

render_operation(x::Term, op::ContractOperation{K}) where K = value_form(Val(K), getfield(x, :T), op.operands...)
render_operation(::Cond, op::ContractOperation{K}) where K = predicate_form(Val(K), op.operands...)

Base.getproperty(x::Term, k::Symbol) = k in (:T, :operation, :form) ? getfield(x, k) : getproperty(projection(x), k)
Base.getproperty(x::Cond, k::Symbol) = k in (:operation, :form) ? getfield(x, k) : getproperty(projection(x), k)

function contract_node(op, args...)
    fields = [a isa Union{Term,Cond} ? a.syntax : a for a in args]
    return "(Vjl.Contract.Expr.$op " * join(fields, " ") * ")"
end

contract_lambda(var, syntax) = "(fun $var => $syntax)"
pack_syntax(parts) = isempty(parts) ? contract_node("unit") : foldr((a, b) -> contract_node("pair", a, b), parts)
converted_syntax(T, a) = contract_node("convert", ".$(INT_TYPES[T])", a)
list_nil(E) = "(@Vjl.Contract.Expr.nil Id $(rep(E)))"

function value_form(::Val{:variable}, T, name)
    return ValueForm(string(name), String[], contract_node("var", name isa ContractBinder ? name : paren(name)))
end
value_form(::Val{:local}, T, value, name) = ValueForm(value.lean, String[], contract_node("var", name))
value_form(::Val{:unit}, T) = ValueForm("()", String[], contract_node("unit"))
value_form(::Val{:boolean}, T, x) = ValueForm(string(x), String[], contract_node("boolean", string(x)))
function value_form(::Val{:integer}, T, x, bare)
    return ValueForm(intlit(x), String[], contract_node("integer", bare ? string(x) : intlit(x)))
end

function value_form(::Val{:integerLimit}, T, limit)
    literal = "IntTy.$(INT_TYPES[T]).$limit"
    return ValueForm(literal, String[], contract_node("integer", literal))
end
value_form(::Val{:float}, T, x) = ValueForm(float_literal(x), String[], contract_node("float", float_bits(x)))
value_form(::Val{:string}, T, x) = ValueForm(lean_bytes(x), String[], contract_node("string", lean_bytes(x)))
value_form(::Val{:asBig}, T, a) = projection(a)

function value_form(::Val{:field}, T, x, k, n, accessor = nothing)
    path = n == 1 ? "" : k < n ? ".2"^(k - 1) * ".1" : ".2"^(n - 1)
    expr = x.syntax
    for _ in 1:k-1
        expr = contract_node("snd", expr)
    end
    k < n && (expr = contract_node("fst", expr))
    display = accessor !== nothing ? "($accessor $(x.lean))" : isempty(path) ? x.lean : "($(x.lean))$path"
    return ValueForm(display, x.defs, expr)
end

function value_form(::Val{:product}, T, parts, conversions, exact, checks)
    defs = cat_defs(parts...)
    nodes = String[]
    for (p, target, check) in zip(parts, conversions, checks)
        isnothing(target) || !check || push!(defs, int_range(target, p.lean))
        push!(nodes, isnothing(target) ? p.syntax : converted_syntax(target, p))
    end
    lean = isempty(parts) ? "()" : foldr((p, tail) -> "($(p.lean), $tail)", parts[1:end-1]; init=last(parts).lean)
    return ValueForm(lean, exact ? String[] : defs, pack_syntax(nodes))
end

const INT_INFIX = Dict(:add => "+", :sub => "-", :mul => "*")
const INT_QUOTIENT = Dict(:div => "Int.tdiv", :rem => "Int.tmod", :fld => "Int.fdiv", :mod => "Int.fmod")

function literal_value(t)
    op = unalias(t).operation
    return op isa Union{ContractOperation{:integer},ContractOperation{:foldedInteger}} ? first(op.operands) : nothing
end

function value_form(::Val{:intBinary}, T, op, a, b, exponent, exact, check)
    defs = cat_defs(a, b)
    lean = if haskey(INT_INFIX, op)
        "($(a.lean) $(INT_INFIX[op]) $(b.lean))"
    elseif haskey(INT_QUOTIENT, op)
        check && push!(defs, "$(b.lean) ≠ 0")
        "($(INT_QUOTIENT[op]) $(a.lean) $(b.lean))"
    elseif op === :pow
        check && push!(defs, "0 ≤ $(b.lean)")
        power = exponent ? string(big(first(b.operation.operands))) : "($(b.lean)).toNat"
        "($(a.lean) ^ $power)"
    elseif op in (:min, :max)
        "($op $(a.lean) $(b.lean))"
    else
        unsupported("integer contract operation $op")
    end
    return ValueForm(lean, exact ? String[] : defs, contract_node("intOp", ".$op", a, b))
end

function value_form(::Val{:intUnary}, T, op, a)
    lean = op === :abs ? "(if $(a.lean) < 0 then -$(a.lean) else $(a.lean))" : "(-$(a.lean))"
    return ValueForm(lean, a.defs, contract_node(string(op), a))
end

function value_form(::Val{:floatUnary}, T, op, a, folded, exact)
    lean = folded ? float_literal(-only(a.operation.operands)) : "(Vjl.Binary64.$op $(a.lean))"
    defs = if op === :sqrt
        exact ? String[] : [a.defs; "(Vjl.Binary64.less $(a.lean) (Vjl.Binary64.zero false)) = false"]
    else
        a.defs
    end
    return ValueForm(lean, defs, contract_node("floatUnary", ".$op", a))
end

value_form(::Val{:floatBinary}, T, op, a, b) = ValueForm("(Vjl.Binary64.$op $(a.lean) $(b.lean))", cat_defs(a, b), contract_node("floatBinary", ".$op", a, b))
value_form(::Val{:floatOfInt}, T, a) = ValueForm("(Vjl.Binary64.ofInt $(a.lean))", a.defs, contract_node("floatOfInt", a))

function value_form(::Val{:bitwise}, T, op, a, b, exact, amount, operand)
    if T === Bool
        infix = op === :and ? "&&" : op === :or ? "||" : "!="
        return ValueForm("($(a.lean) $infix $(b.lean))", cat_defs(a, b), contract_node("boolOp", ".$op", a, b))
    end
    tag = ".$(INT_TYPES[T])"
    defs = cat_defs(a, b)
    if op in (:shl, :lshr, :ashr) && !exact
        amount && push!(defs, "0 ≤ $(b.lean) ∧ IntTy.i64.InRange $(b.lean)")
        operand && push!(defs, "IntTy$tag.InRange $(a.lean)")
    end
    return ValueForm("(IntTy$tag.wrap (BitOp.apply $tag .$op $(a.lean) $(b.lean)))", defs,
                     contract_node("bitBinary", tag, ".$op", a, b))
end

function value_form(::Val{:complement}, T, a)
    tag = ".$(INT_TYPES[T])"
    return ValueForm("(IntTy$tag.wrap (BitFn.apply $tag .not $(a.lean)))", a.defs, contract_node("complement", tag, a))
end

function value_form(::Val{:if}, T, c, a, b, exact)
    defs = String[]
    if !exact
        c.total || push!(defs, c.d)
        isempty(a.defs) || push!(defs, "$(paren(c.t)) → $(conjoin(a.defs))")
        isempty(b.defs) || push!(defs, "$(paren(c.f)) → $(conjoin(b.defs))")
    end
    return ValueForm("(if $(c.t) then $(a.lean) else $(b.lean))", defs, contract_node("cond", c, a, b))
end

function value_form(::Val{:truthValue}, T, c, exact)
    return ValueForm("(@decide $(paren(c.t)) $CONTRACT_DECISION)", c.total || exact ? String[] : [c.d],
                     contract_node("truthValue", c))
end

function let_syntax(bindings, result)
    tree = result.syntax
    for (var, rhs) in reverse(bindings)
        tree = contract_node("letE", rhs, contract_lambda(var, tree))
    end
    return tree
end

function value_form(::Val{:let}, T, bindings, result)
    return ValueForm(result.lean, [cat_defs((rhs for (_, rhs) in bindings)...); result.defs], let_syntax(bindings, result))
end

function predicate_form(::Val{:let}, bindings, result)
    defs = cat_defs((rhs for (_, rhs) in bindings)...)
    return PredicateForm(conjoin([defs; result.t]), conjoin([defs; result.f]), isempty(defs) && result.total,
                         both(conjoin(defs), result.d), let_syntax(bindings, result))
end

function predicate_leaf(defs, holds, refutes, tree)
    return PredicateForm(conjoin([defs; holds]), conjoin([defs; refutes]), isempty(defs), conjoin(defs), tree)
end

predicate_form(::Val{:truth}, a) = predicate_leaf(a.defs, "$(a.lean) = true", "$(a.lean) = false", a.syntax)
predicate_form(::Val{:boolean}, b) = PredicateForm(b ? "True" : "False", b ? "False" : "True", true, "True", contract_node("boolean", string(b)))
predicate_form(::Val{:not}, a) = PredicateForm(a.f, a.t, a.total, a.d, contract_node("not", a))
predicate_form(::Val{:total}, c) = PredicateForm(c.t, "¬$(paren(c.t))", true, "True", c.syntax)

function predicate_form(::Val{:andThen}, a, b)
    f = a.total ? "$(paren(a.f)) ∨ $(paren(b.f))" : "$(paren(a.f)) ∨ ($(paren(a.t)) ∧ $(paren(b.f)))"
    return PredicateForm("$(paren(a.t)) ∧ $(paren(b.t))", f, a.total && b.total, both(a.d, implies(a.t, b.d)), contract_node("andThen", a, b))
end

function predicate_form(::Val{:orElse}, a, b)
    t = a.total ? "$(paren(a.t)) ∨ $(paren(b.t))" : "$(paren(a.t)) ∨ ($(paren(a.f)) ∧ $(paren(b.t)))"
    return PredicateForm(t, "$(paren(a.f)) ∧ $(paren(b.f))", a.total && b.total, both(a.d, implies(a.f, b.d)), contract_node("orElse", a, b))
end

function predicate_form(::Val{:if}, c, a, b)
    node = contract_node("cond", c, a, b)
    if c.total
        return PredicateForm("($(paren(c.t)) → $(paren(a.t))) ∧ (¬$(paren(c.t)) → $(paren(b.t)))",
                             "($(paren(c.t)) → $(paren(a.f))) ∧ (¬$(paren(c.t)) → $(paren(b.f)))", a.total && b.total,
                             both(implies(c.t, a.d), implies("¬$(paren(c.t))", b.d)), node)
    end
    return PredicateForm("($(paren(c.t)) ∧ $(paren(a.t))) ∨ ($(paren(c.f)) ∧ $(paren(b.t)))",
                         "($(paren(c.t)) ∧ $(paren(a.f))) ∨ ($(paren(c.f)) ∧ $(paren(b.f)))", false,
                         both(c.d, implies(c.t, a.d), implies(c.f, b.d)), node)
end

function value_form(::Val{:list}, T, parts, convert, exact, checks)
    E = eltype(T)
    defs = cat_defs(parts...)
    nodes = String[]
    for (p, change, check) in zip(parts, convert, checks)
        change && check && push!(defs, int_range(E, p.lean))
        push!(nodes, change ? converted_syntax(E, p) : p.syntax)
    end
    tree = foldr((a, b) -> contract_node("cons", a, b), nodes; init=list_nil(E))
    return ValueForm("[" * join((p.lean for p in parts), ", ") * "]", exact ? String[] : defs, tree)
end

function value_form(::Val{:concat}, T, parts, binders, exact, checks)
    E = eltype(T)
    pieces, nodes = String[], String[]
    defs = cat_defs(parts...)
    for (p, k, check) in zip(parts, binders, checks)
        if p.T <: Vector
            push!(pieces, p.lean)
            if k === nothing
                push!(nodes, p.syntax)
            else
                check && push!(defs, "∀ $k ∈ $(p.lean), $(int_range(E, k))")
                push!(nodes, contract_node("map", p, contract_lambda(k, converted_syntax(E, contract_node("var", k)))))
            end
        else
            push!(pieces, "[$(p.lean)]")
            change = p.T !== E && isfixed(E)
            change && check && push!(defs, int_range(E, p.lean))
            push!(nodes, contract_node("cons", change ? converted_syntax(E, p) : p.syntax, list_nil(E)))
        end
    end
    return ValueForm("(" * join(pieces, " ++ ") * ")", exact ? String[] : defs, foldr((a, b) -> contract_node("append", a, b), nodes))
end

function value_form(::Val{:convert}, T, a, exact, check)
    change = T !== BigInt
    defs = change && check ? [a.defs; int_range(T, a.lean)] : a.defs
    return ValueForm(a.lean, exact ? String[] : defs, change ? converted_syntax(T, a) : a.syntax)
end

value_form(::Val{:length}, T, a) = ValueForm("(($(a.lean)).length : Int)", a.defs, contract_node("size", a))
value_form(::Val{:strLength}, T, a) = ValueForm("((Vjl.strChars 0 $(a.lean) : Nat) : Int)", a.defs, contract_node("strLength", a))
value_form(::Val{:matrixLength}, T, a) = ValueForm("(($(a.lean)).rows * ($(a.lean)).cols)", a.defs, contract_node("matrixLength", a))
value_form(::Val{:sum}, T, a) = ValueForm("($(a.lean)).sum", a.defs, contract_node("sum", a))

function value_form(::Val{:dimension}, T, a, d, exact)
    defs = exact ? String[] : [cat_defs(a, d); "1 ≤ $(d.lean)"]
    return ValueForm("(Vjl.MatrixValue.dimension $(a.lean) $(d.lean))", defs, contract_node("matrixSize", a, d))
end

function value_form(::Val{:matrixGet}, T, a, i, j, exact)
    r, c = "($(a.lean)).rows", "($(a.lean)).cols"
    bounds = "(1 ≤ $(i.lean) ∧ $(i.lean) ≤ $r) ∧ (1 ≤ $(j.lean) ∧ $(j.lean) ≤ $c)"
    return ValueForm("(Vjl.MatrixValue.get $(a.lean) $(i.lean) $(j.lean))", exact ? String[] : [cat_defs(a, i, j); bounds], contract_node("matrixGet", a, i, j))
end

function value_form(::Val{:index}, T, a, i, mode, exact)
    len = "(($(a.lean)).length : Int)"
    bounds = mode === :edge ? ["1 ≤ $len"] : mode === :checked ? ["1 ≤ $(i.lean) ∧ $(i.lean) ≤ $len"] : String[]
    defs = mode === :bound ? String[] : mode === :edge ? [a.defs; bounds] : [cat_defs(a, i); bounds]
    return ValueForm("($(a.lean))⟦$(i.lean)⟧", exact ? String[] : defs, contract_node("get", a, i))
end

function value_form(::Val{:slice}, T, a, r, exact, check)
    len = "(($(a.lean)).length : Int)"
    bounds = check ? ["$(r.hi) < $(r.lo) ∨ (1 ≤ $(r.lo) ∧ $(r.hi) ≤ $len)"] : String[]
    return ValueForm("(Vjl.slice $(a.lean) $(r.lo) $(r.hi))", exact ? String[] : [a.defs; r.defs; bounds], contract_node("slice", a, r.lower, r.upper))
end

function value_form(::Val{:generator}, T, sum, dom, body, k, exact)
    range = "Vjl.irange $(dom.lo) $(dom.hi)"
    lean = "(($range).map (fun $k => $(body.lean)))" * (sum ? ".sum" : "")
    defs = copy(dom.defs)
    isempty(body.defs) || push!(defs, "∀ $k ∈ $range, $(conjoin(body.defs))")
    tree = contract_node("map", contract_node("range", dom.lower, dom.upper), contract_lambda(k, body.syntax))
    return ValueForm(lean, exact ? String[] : defs, sum ? contract_node("sum", tree) : tree)
end

function predicate_form(::Val{:comparison}, op, a, b)
    rel = RELATIONS[op]
    p = "$(a.lean) $rel $(b.lean)"
    tree = if op === :(==)
        contract_node("eq", a, b)
    elseif op in (:(!=), :≠)
        contract_node("not", contract_node("eq", a, b))
    else
        tag = op === :< ? "lt" : op in (:<=, :≤) ? "le" : op === :> ? "gt" : "ge"
        contract_node("relation", ".$tag", a, b)
    end
    return predicate_leaf(cat_defs(a, b), p, "¬($p)", tree)
end

function predicate_form(::Val{:floatComparison}, op, a, b)
    equal = op in (:(==), :(!=), :≠)
    swap = op in (:>, :>=, :≥)
    first, second = swap ? (b, a) : (a, b)
    name = equal ? "eqIEEE" : op in (:<, :>) ? "less" : "lessEqual"
    negated = op in (:(!=), :≠)
    p = "(Vjl.Binary64.$name $(first.lean) $(second.lean)) = " * (negated ? "false" : "true")
    tag = equal ? (negated ? "ne" : "eq") : swap ? (op === :> ? "gt" : "ge") : (op === :< ? "lt" : "le")
    return predicate_leaf(cat_defs(a, b), p, "¬($p)", contract_node("floatBinary", ".$tag", a, b))
end

function predicate_form(::Val{:isempty}, a)
    p = "($(a.lean)).length = 0"
    return predicate_leaf(a.defs, p, "¬($p)", contract_node("eq", contract_node("size", a), contract_node("integer", "0")))
end

function predicate_form(::Val{:parity}, op, a)
    p = op === :iszero ? "$(a.lean) = 0" : op === :iseven ? "$(a.lean) % 2 = 0" : "$(a.lean) % 2 = 1"
    lhs = op === :iszero ? a.syntax : contract_node("intOp", ".mod", a, contract_node("integer", "2"))
    return predicate_leaf(a.defs, p, "¬($p)", contract_node("eq", lhs, contract_node("integer", op === :isodd ? "1" : "0")))
end

function predicate_form(::Val{:rangeMember}, x, r)
    p = "$(r.lo) ≤ $(x.lean) ∧ $(x.lean) ≤ $(r.hi)"
    return predicate_leaf([x.defs; r.defs], p, "¬($p)", contract_node("member", x, contract_node("range", r.lower, r.upper)))
end

function predicate_form(::Val{:member}, x, xs)
    return predicate_leaf(cat_defs(x, xs), "$(x.lean) ∈ $(xs.lean)", "$(x.lean) ∉ $(xs.lean)", contract_node("member", x, xs))
end

function predicate_form(::Val{:quantifier}, which, dom, k, j, ck, earlier)
    range = "Vjl.irange $(dom.lo) $(dom.hi)"
    cj = ck.total ? ck : rename_binders(earlier, ck)
    if which === :all
        t = "∀ $k ∈ $range, $(ck.t)"
        f = ck.total ? "∃ $k ∈ $range, $(ck.f)" : "∃ $k ∈ $range, $(paren(ck.f)) ∧ ∀ $j ∈ $range, $j < $k → $(cj.t)"
    else
        t = ck.total ? "∃ $k ∈ $range, $(ck.t)" : "∃ $k ∈ $range, $(paren(ck.t)) ∧ ∀ $j ∈ $range, $j < $k → $(cj.f)"
        f = "∀ $k ∈ $range, $(ck.f)"
    end
    dk = ck.total ? "True" : "∀ $k ∈ $range, $(implies("∀ $j ∈ $range, $j < $k → $(which === :all ? cj.t : cj.f)", ck.d))"
    tree = contract_node("scan", string(which === :all), string(ck.total), dom.lower, dom.upper, contract_lambda(k, ck.syntax))
    return PredicateForm(conjoin([dom.defs; t]), conjoin([dom.defs; f]), ck.total && isempty(dom.defs), both(conjoin(dom.defs), dk), tree)
end

function value_form(::Val{:domain}, T, c, body, exact)
    lean = "(if $(c.t) then $(body.lean) else default)"
    tree = contract_node("cond", c, body, contract_node("undefined"))
    defs = isempty(body.defs) ? [c.t] : [c.t, implies(c.t, conjoin(body.defs))]
    return ValueForm(lean, exact ? String[] : defs, tree)
end

function predicate_form(::Val{:domain}, c, body)
    t = "$(paren(c.t)) ∧ $(paren(body.t))"
    f = "$(paren(c.t)) ∧ $(paren(body.f))"
    d = body.total ? c.t : "$(paren(c.t)) ∧ $(paren(body.d))"
    return PredicateForm(t, f, false, d, contract_node("cond", c, body, contract_node("undefined")))
end

function value_form(::Val{:specCall}, T, d, parts, types, self, exact, known)
    args = spec_args(parts)
    defs = cat_defs(parts...)
    d.ok && !known && push!(defs, "$(d.name).ok $args" * (d.recursive ? " = true" : ""))
    return ValueForm("($(d.name) $args)", exact ? String[] : defs, call_syntax(self, d, parts, types))
end

function predicate_form(::Val{:specCall}, d, parts, types, self, known)
    args = spec_args(parts)
    call = "$(d.name) $args"
    tree = call_syntax(self, d, parts, types)
    total = !d.ok || known
    f = total ? "¬($call)" : "$(d.name).f $args"
    domain = total ? "True" : "$(d.name).d $args"
    defs = cat_defs(parts...)
    isempty(defs) && return PredicateForm(call, f, total, domain, tree)
    return PredicateForm(conjoin([defs; call]), conjoin([defs; f]), false, both(conjoin(defs), domain), tree)
end

function value_form(::Val{:foldedInteger}, T, x, expression)
    literal = intlit(x)
    display = expression === nothing || ncodeunits(literal) <= ncodeunits(expression.lean) ? literal : expression.lean
    return ValueForm(display, String[], contract_node("integer", display))
end

function value_form(::Val{:vocabulary}, T, which, parts, check)
    args = join((p.lean for p in parts), " ")
    defs = cat_defs(parts...)
    vs = packed_arguments("argv'", length(parts))
    if which === :bit
        display = "(Vjl.Contract.Library.bit $args)"
        value = "(Vjl.Contract.Library.bit $(vs[1]) $(vs[2]))"
        meaning = "Vjl.Contract.Outcome.checked $value (0 ≤ $(vs[2]))"
        runner = "if 0 ≤ $(vs[2]) then some $value else none"
        check && push!(defs, "0 ≤ $(parts[2].lean)")
    elseif which === :lsb_bits
        display = "(Vjl.Contract.Library.lsbBits $args)"
        value = "(Vjl.Contract.Library.lsbBits $(vs[1]) $(vs[2]) $(vs[3]))"
        meaning = "Vjl.Contract.Outcome.checked $value ($(vs[3]) ≤ 63)"
        runner = "if $(vs[3]) ≤ 63 then some $value else none"
        check && push!(defs, "$(parts[3].lean) ≤ 63")
    elseif which === :msb_bits
        display = "(Vjl.Contract.Library.msbBits $args)"
        value = "(Vjl.Contract.Library.msbBits $(vs[1]) $(vs[2]) $(vs[3]))"
        meaning = "Vjl.Contract.Outcome.checked $value ($(vs[3]) ≤ 63)"
        runner = "if $(vs[3]) ≤ 63 then some $value else none"
        check && push!(defs, "$(parts[3].lean) ≤ 63")
    elseif which === :bits
        display = "(Vjl.Contract.Library.bits $args)"
        value = "(Vjl.Contract.Library.bits $(vs[1]) $(vs[2]) $(vs[3]))"
        cond = "0 ≤ $(vs[2]) ∧ 0 ≤ $(vs[3]) ∧ $(vs[3]) ≤ 63"
        meaning = "Vjl.Contract.Outcome.checked $value ($cond)"
        runner = "if $cond then some $value else none"
        check[1] && push!(defs, "0 ≤ $(parts[2].lean)")
        check[2] && push!(defs, "0 ≤ $(parts[3].lean) ∧ $(parts[3].lean) ≤ 63")
    elseif which === :reverse_bits
        display = "(Vjl.Contract.Library.reverseBits $args)"
        value = "(Vjl.Contract.Library.reverseBits $(vs[1]) $(vs[2]))"
        cond = "0 ≤ $(vs[2]) ∧ $(vs[2]) ≤ 63"
        meaning = "Vjl.Contract.Outcome.checked $value ($cond)"
        runner = "if $cond then some $value else none"
        check && push!(defs, "0 ≤ $(parts[2].lean) ∧ $(parts[2].lean) ≤ 63")
    elseif which === :popcount
        display = "(Vjl.Contract.Library.popcount $args)"
        value = "(Vjl.Contract.Library.popcount $(vs[1]))"
        meaning = "Vjl.Contract.Outcome.checked $value (0 ≤ $(vs[1]))"
        runner = "if 0 ≤ $(vs[1]) then some $value else none"
        check && push!(defs, "0 ≤ $(parts[1].lean)")
    elseif which in (:maximum, :minimum)
        display = "(Vjl.Contract.Library.$which $args)"
        value = "(Vjl.Contract.Library.$which $(vs[1]))"
        cond = "1 ≤ (($(vs[1])).length : Int)"
        meaning = "Vjl.Contract.Outcome.checked $value ($cond)"
        runner = "if $cond then some $value else none"
        check && push!(defs, "1 ≤ (($(parts[1].lean)).length : Int)")
    elseif which === :findfirst
        display = "(Vjl.Contract.Library.findFirst $args)"
        value = "(Vjl.Contract.Library.findFirst $(vs[1]) $(vs[2]))"
        meaning = "Vjl.Contract.Outcome.pure $value"
        runner = "some $value"
    elseif which === :haskey
        display = "(Vjl.IntDict.has $args)"
        value = "(Vjl.IntDict.has $(vs[1]) $(vs[2]))"
        meaning = "Vjl.Contract.Outcome.pure $value"
        runner = "some $value"
    elseif which === :dict_get
        display = "(Vjl.IntDict.get $args)"
        value = "(Vjl.IntDict.get $(vs[1]) $(vs[2]) $(vs[3]))"
        meaning = "Vjl.Contract.Outcome.pure $value"
        runner = "some $value"
    elseif which === :dict_index
        display = "(Vjl.IntDict.get $args 0)"
        value = "(Vjl.IntDict.get $(vs[1]) $(vs[2]) 0)"
        cond = "Vjl.IntDict.has $(vs[1]) $(vs[2]) = true"
        meaning = "Vjl.Contract.Outcome.checked $value ($cond)"
        runner = "if $cond then some $value else none"
        check && push!(defs, "Vjl.IntDict.has $args = true")
    elseif which === :dict_length
        display = "(($(parts[1].lean)).length : Int)"
        value = "(($(vs[1])).length : Int)"
        meaning = "Vjl.Contract.Outcome.pure $value"
        runner = "some $value"
    elseif which === :issorted
        display = "(Vjl.Contract.Library.sorted $args)"
        value = "(Vjl.Contract.Library.sorted $(vs[1]))"
        meaning = "Vjl.Contract.Outcome.pure $value"
        runner = "some $value"
    else
        display = "(Vjl.Contract.Library.slice $args)"
        value = "(Vjl.Contract.Library.slice $(vs[1]) $(vs[2]) $(vs[3]))"
        meaning = "Vjl.Contract.Outcome.pure $value"
        runner = "some $value"
    end
    argtype = rep(Tuple{(p.T for p in parts)...})
    tree = contract_node("call", "\"$which\"", "(fun (argv' : $argtype) => $meaning)", "(fun (argv' : $argtype) => $runner)",
                         pack_syntax([p.syntax for p in parts]))
    return ValueForm(display, defs, tree)
end
