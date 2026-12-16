# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

real_arithmetic(ts...) = any(t -> t.T === VjlReal, ts)

function real_term(env, op, args, T)
    push!(env.ctx.spec_imports, "Mathlib.Data.Real.Basic")
    return term(T, :real, op, args, env.exact)
end

function real_operation(op, xs)
    x = first(xs)
    op === :gamma && return "(Real.Gamma $x)", "(∀ pole' : Nat, $x ≠ -(pole' : ℝ))"
    op === :realInt && return "(($x : Int) : ℝ)", nothing
    op === :realFloat && return "((Vjl.Binary64.toRat $x : ℚ) : ℝ)", "(Vjl.Binary64.isFinite $x = true)"
    op === :realNeg && return "(-$x)", nothing
    op === :realAbs && return "(abs $x)", nothing
    y = xs[2]
    haskey(RELATIONS, op) && return "(decide ($x $(RELATIONS[op]) $y))", nothing
    op === :realPow && return "($x ^ ($y).toNat)", "(0 ≤ $y)"
    op in (:+, :-, :*, :/) || unsupported("real contract operation $op")
    return "($x $op $y)", op === :/ ? "($y ≠ 0)" : nothing
end

function value_form(::Val{:real}, T, op, args, exact)
    vs = packed_arguments("mathArgs'", length(args))
    argtype = rep(Tuple{(t.T for t in args)...})
    value, domain = real_operation(op, vs)
    meaning = domain === nothing ? ".pure $value" : ".checked $value $domain"
    method = "(fun (mathArgs' : $argtype) => $meaning)"
    runner = "(fun (mathArgs' : $argtype) => Vjl.Contract.Outcome.result ($method mathArgs'))"
    name = haskey(RELATIONS, op) ? :realComparison : op in (:+, :-, :*, :/) ? Symbol("real", op) : op
    tree = contract_node("call", "\"$name\"", method, runner, pack_syntax([t.syntax for t in args]))
    display, guard = real_operation(op, [t.lean for t in args])
    defs = cat_defs(args...)
    guard === nothing || push!(defs, guard)
    return ValueForm(display, exact ? String[] : defs, tree)
end

function math_real(env, t)
    t.T === VjlReal && return t
    isint(t.T) && return real_term(env, :realInt, [t], VjlReal)
    t.T === Float64 || unsupported("cannot lift $(t.T) to VjlReal")
    return real_term(env, :realFloat, [t], VjlReal)
end

real_binary(env, op, a, b) = real_term(env, op, [math_real(env, a), math_real(env, b)], VjlReal)

function predicate_form(::Val{:realComparison}, comparison)
    op, args, _ = comparison.operation.operands
    x, y = args
    p = "($(x.lean) $(RELATIONS[op]) $(y.lean))"
    return predicate_leaf(comparison.defs, p, "¬$p", comparison.syntax)
end

function real_quantifier(env, which, var, iter, body)
    length(iter.args) == 3 || unsupported("closedinterval needs two endpoints")
    named_constant(env, :closedinterval) === Some(VJL.closedinterval) ||
        unsupported("the program gives closedinterval another meaning")
    lo, hi = [math_real(env, value(env, arg)) for arg in iter.args[2:end]]
    k = fresh(env, var)
    p = with_var(e -> cond(e, body), env, var, Domain(lo, hi, VjlReal, nothing), k)
    return predicate(:realInterval, which, lo, hi, k, p)
end

function predicate_form(::Val{:realInterval}, which, lo, hi, k, p)
    kind = which === :all ? "true" : "false"
    method = "(fun (ends' : ℝ × ℝ) => Vjl.Contract.Outcome.quantify (α := ℝ) $kind (fun r : ℝ => r ∈ Set.Icc ends'.1 ends'.2) (fun ($k : ℝ) => Vjl.Contract.Expr.denote $(p.syntax)))"
    runner = "(fun (ends' : ℝ × ℝ) => Vjl.Contract.Outcome.result ($method ends'))"
    tree = contract_node("call", "\"$which\"", method, runner, contract_node("pair", lo, hi))
    outcome = "(Vjl.Contract.Expr.denote $tree)"
    return PredicateForm("($outcome.Holds)", "($outcome.Refutes)", false, "($outcome.defined)", tree)
end
