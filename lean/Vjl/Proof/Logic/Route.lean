/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean.Meta.Tactic.Grind.Main
import Lean.Elab.Tactic.Omega

open Lean Meta

namespace Vjl.Logic.Route

theorem mul_self_nonneg (x : Int) : 0 ≤ x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · exact Int.mul_nonneg_of_nonpos_of_nonpos h h

theorem nonneg_of_le {a b : Int} (h : a ≤ b) : 0 ≤ b - a := Int.sub_nonneg_of_le h
theorem pos_of_lt {a b : Int} (h : a < b) : 0 < b - a := Int.sub_pos_of_lt h
theorem pos_of_not_le {a b : Int} (h : ¬a ≤ b) : 0 < a - b := Int.sub_pos_of_lt (Int.not_le.mp h)
theorem nonneg_of_not_lt {a b : Int} (h : ¬a < b) : 0 ≤ a - b := Int.sub_nonneg_of_le (Int.not_lt.mp h)
theorem sub_one_nonneg {a : Int} (h : 0 < a) : 0 ≤ a - 1 := Int.sub_nonneg_of_le h

def isInt (t : Expr) : MetaM Bool := do return (← whnfR t).isConstOf ``Int

theorem sq_nonneg (x : Int) : 0 ≤ x ^ 2 := by
  rw [Int.pow_succ, Int.pow_one]; exact mul_self_nonneg x

theorem le_of_lt' {a : Int} (h : 0 < a) : 0 ≤ a := Int.le_of_lt h

def omegaArgs (n : Name) (k : Nat) : List Nat :=
  if k == 6 && [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``HPow.hPow,
      ``HShiftLeft.hShiftLeft, ``HShiftRight.hShiftRight].contains n then [4, 5]
  else if k == 3 && [``Neg.neg, ``Nat.cast, ``Prod.fst, ``Prod.snd].contains n then [2]
  else if k == 4 && [``Min.min, ``Max.max, ``Prod.mk].contains n then [2, 3]
  else if k == 1 && [``Nat.succ, ``Int.negSucc, ``Int.toNat, ``Int.natAbs].contains n then [0]
  else []

mutual

partial def opaqueTerm (e : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  match e with
  | .mdata _ b => opaqueTerm b acc
  | .fvar _ | .lit _ | .bvar _ | .sort _ => return acc
  | _ =>
    if e.nat?.isSome then return acc
    if let .const n _ := e.getAppFn then
      let args := e.getAppArgs
      if let #[_, c, _, t, f] := args then
        if n == ``ite then return ← opaqueTerm f (← opaqueTerm t (← opaqueProp c acc))
      let ps := omegaArgs n args.size
      unless ps.isEmpty do return ← ps.foldlM (fun acc p => opaqueTerm args[p]! acc) acc
    if e.hasLooseBVars || e.hasExprMVar || acc.contains e then return acc
    return acc.push e

partial def opaqueProp (p : Expr) (acc : Array Expr) : MetaM (Array Expr) := do
  let p ← whnfR p
  if let .forallE _ a b _ := p then
    if b.hasLooseBVars then return acc
    return ← opaqueProp b (← opaqueProp a acc)
  let .const n _ := p.getAppFn | return acc
  let args := p.getAppArgs
  let numeric (α : Expr) : MetaM Bool := do
    let α ← whnfR α
    return α.isConstOf ``Int || α.isConstOf ``Nat
  if let #[α, x, y] := args then
    if n == ``Eq || n == ``Ne then
      unless ← numeric α do return acc
      return ← opaqueTerm y (← opaqueTerm x acc)
  if let #[α, _, x, y] := args then
    if [``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Dvd.dvd].contains n then
      unless ← numeric α do return acc
      return ← opaqueTerm y (← opaqueTerm x acc)
  if let #[a] := args then
    if n == ``Not then return ← opaqueProp a acc
  if let #[a, b] := args then
    if [``And, ``Or, ``Iff].contains n then return ← opaqueProp b (← opaqueProp a acc)
  return acc

end

partial def omegaShape (p : Expr) : MetaM Expr := do
  let p ← whnfR p
  if let .forallE n a b bi := p then
    if b.hasLooseBVars then return p
    return .forallE n (← omegaShape a) (← omegaShape b) bi
  let f := p.getAppFn
  let .const c _ := f | return p
  if let #[a] := p.getAppArgs then
    if c == ``Not then return mkApp f (← omegaShape a)
  if let #[a, b] := p.getAppArgs then
    if [``And, ``Or, ``Iff].contains c then return mkApp2 f (← omegaShape a) (← omegaShape b)
  return p

register_option vjl.omegaBudget : Nat := {
  defValue := 200000
  descr := "case splits and Fourier-Motzkin constraints one automatic `omega` call may produce before it gives up"
}

open Lean.Elab.Tactic.Omega in
def charge (fuel : IO.Ref Nat) (cost : Nat) : OmegaM Unit := do
  let n ← fuel.get
  if n < cost then throwError "vjl: omega used its budget (vjl.omegaBudget)"
  fuel.set (n - cost)
  Core.checkSystem "vjl omega"

open Lean.Elab.Tactic.Omega in
def eliminateOnce (fuel : IO.Ref Nat) (p : Problem) : OmegaM Problem := do
  let d ← Problem.fourierMotzkinSelect p.fourierMotzkinData
  charge fuel (d.size + 1)
  let mut r : Problem := { assumptions := p.assumptions, eliminations := p.eliminations }
  for f in d.irrelevant do
    r := r.insertConstraint f
  for (f, b) in d.lowerBounds do
    for (g, a) in d.upperBounds do
      r := r.addConstraint (Fact.combo a f (-b) g).tidy
  return r

open Lean.Elab.Tactic.Omega in
partial def eliminate (fuel : IO.Ref Nat) (p : Problem) : OmegaM Problem := do
  if !p.possible || p.isEmpty then return p
  let p ← eliminateOnce fuel p
  if !p.possible then return p
  eliminate fuel (← p.solveEqualities)

open Lean.Elab.Tactic.Omega in
mutual

partial def splitBounded (fuel : IO.Ref Nat) (m : MetaProblem) : OmegaM Expr := do
  match m.disjunctions with
  | [] => throwError "vjl: omega could not prove the goal"
  | h :: t =>
    charge fuel 1
    let hType ← whnfD (← inferType h)
    let_expr Or hType₁ hType₂ := hType | throwError "vjl: omega met an unexpected disjunction {hType}"
    let p₁? ← withoutModifyingState do withLocalDeclD `h₁ hType₁ fun h₁ => do
      let (m₁, n) ← ({ m with facts := [h₁], disjunctions := t } : MetaProblem).processFacts
      if 0 < n then return some (← mkLambdaFVars #[h₁] (← implBounded fuel m₁))
      return none
    match p₁? with
    | some p₁ =>
      withLocalDeclD `h₂ hType₂ fun h₂ => do
        let p₂ ← implBounded fuel { m with facts := [h₂], disjunctions := t }
        return mkApp6 (mkConst ``Or.elim) hType₁ hType₂ (mkConst ``False) h p₁ (← mkLambdaFVars #[h₂] p₂)
    | none => splitBounded fuel { m with disjunctions := t }

partial def implBounded (fuel : IO.Ref Nat) (m : MetaProblem) : OmegaM Expr := do
  let (m, _) ← m.processFacts
  guard m.facts.isEmpty
  let p' ← eliminate fuel m.problem
  if p'.possible then return ← splitBounded fuel m
  match p'.proveFalse? with
  | some prf => instantiateMVars (← prf)
  | none => throwError "vjl: omega found no contradiction"

end

def omegaBounded (facts : List Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let fuel ← IO.mkRef (vjl.omegaBudget.get (← getOptions))
  g.assign (← Lean.Elab.Tactic.Omega.OmegaM.run (implBounded fuel { facts }) {})

def omegaOpaque (hyps : List Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let mut atoms : Array Expr := #[]
  let mut facts : Array (Expr × Expr) := #[]
  for h in hyps do
    let ty ← instantiateMVars (← inferType h)
    if ← isProp ty then
      let ty ← omegaShape ty
      atoms ← opaqueProp ty atoms
      facts := facts.push (h, ty)
  if atoms.isEmpty then return ← omegaBounded hyps g
  let mut reps : Array Expr := #[]
  let mut cls : Array Nat := #[]
  for a in atoms do
    let same ← reps.findIdxM? fun r => do
      if r.getAppFn != a.getAppFn || r.getAppNumArgs != a.getAppNumArgs then return false
      withTransparency .instances (isDefEq r a)
    cls := cls.push (same.getD reps.size)
    if same.isNone then reps := reps.push a
  let tys ← reps.mapM inferType
  withLocalDeclsD (tys.map fun t => (`atom, fun _ => pure t)) fun vs => do
    let sub : Std.HashMap Expr Expr := (atoms.zip cls).foldl (fun m (a, c) => m.insert a vs[c]!) {}
    let mut keep : Array Expr := #[]
    let mut moved : Array (Expr × Expr) := #[]
    for (h, ty) in facts do
      let ty' := ty.replace (sub[·]?)
      if ty' == ty then keep := keep.push h
      else if ← isTypeCorrect ty' then moved := moved.push (h, ty')
    withLocalDeclsD (moved.map fun (_, t) => (`fact, fun _ => pure t)) fun hs => do
      let m ← mkFreshExprMVar (mkConst ``False)
      omegaBounded (keep.toList ++ hs.toList) m.mvarId!
      g.assign (mkAppN (← mkLambdaFVars (vs ++ hs) (← instantiateMVars m)) (reps ++ moved.map (·.1)))

def omegaProve (p : Expr) : MetaM (Option Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let s ← saveState
  try
    let some g ← m.mvarId!.falseOrByContra | return some (← instantiateMVars m)
    g.withContext do
      let hyps := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail) |>.map (·.toExpr)
      omegaOpaque hyps g
    return some (← instantiateMVars m)
  catch _ =>
    s.restore
    return none

abbrev SignCache := IO.Ref (Std.HashMap Expr (Option (Bool × Expr)))

partial def sign? (cache : SignCache) (e : Expr) : MetaM (Option (Bool × Expr)) := do
  let e := e.consumeMData
  if let some r := (← cache.get)[e]? then return r
  let r ← go e
  cache.modify (·.insert e r)
  return r
where
  go (e : Expr) : MetaM (Option (Bool × Expr)) := do
    let atom : MetaM (Option (Bool × Expr)) := do
      if e.hasLooseBVars || e.hasMVar then return none
      if let some pf ← omegaProve (← mkAppM ``LT.lt #[toExpr (0 : Int), e]) then return some (true, pf)
      if let some pf ← omegaProve (← mkAppM ``LE.le #[toExpr (0 : Int), e]) then return some (false, pf)
      return none
    if e.isAppOfArity ``Nat.cast 3 then
      if let some pf ← omegaProve (← mkAppM ``LT.lt #[toExpr (0 : Int), e]) then return some (true, pf)
      return some (false, ← mkAppM ``Int.natCast_nonneg #[e.getArg! 2])
    if e.isAppOfArity ``HMul.hMul 6 && e.getArg! 4 == e.getArg! 5 then
      return some (false, ← mkAppM ``mul_self_nonneg #[e.getArg! 4])
    if e.isAppOfArity ``HMul.hMul 6 then
      let some (sa, pa) ← sign? cache (e.getArg! 4) | return ← atom
      let some (sb, pb) ← sign? cache (e.getArg! 5) | return ← atom
      if sa && sb then return some (true, ← mkAppM ``Int.mul_pos #[pa, pb])
      let pa ← if sa then mkAppM ``le_of_lt' #[pa] else pure pa
      let pb ← if sb then mkAppM ``le_of_lt' #[pb] else pure pb
      return some (false, ← mkAppM ``Int.mul_nonneg #[pa, pb])
    if e.isAppOfArity ``HAdd.hAdd 6 then
      let some (sa, pa) ← sign? cache (e.getArg! 4) | return ← atom
      let some (sb, pb) ← sign? cache (e.getArg! 5) | return ← atom
      match sa, sb with
      | true, true => return some (true, ← mkAppM ``Int.add_pos #[pa, pb])
      | true, false => return some (true, ← mkAppM ``Int.add_pos_of_pos_of_nonneg #[pa, pb])
      | false, true => return some (true, ← mkAppM ``Int.add_pos_of_nonneg_of_pos #[pa, pb])
      | false, false => return some (false, ← mkAppM ``Int.add_nonneg #[pa, pb])
    if e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Int then
      let b := e.getArg! 4
      if (e.getArg! 5).nat? == some 2 then
        if let some (true, pb) ← sign? cache b then return some (true, ← mkAppOptM ``Int.pow_pos #[b, e.getArg! 5, pb])
        return some (false, ← mkAppOptM ``sq_nonneg #[b])
      let some (sb, pb) ← sign? cache b | return none
      if sb then return some (true, ← mkAppOptM ``Int.pow_pos #[b, e.getArg! 5, pb])
      return some (false, ← mkAppOptM ``Int.pow_nonneg #[b, e.getArg! 5, pb])
    atom

partial def natPos? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``HMul.hMul 6 then
    let some pa ← natPos? (e.getArg! 4) | return none
    let some pb ← natPos? (e.getArg! 5) | return none
    return some (← mkAppM ``Nat.mul_pos #[pa, pb])
  if e.isAppOfArity ``HAdd.hAdd 6 then
    if let some pa ← natPos? (e.getArg! 4) then return some (← mkAppM ``Nat.add_pos_left #[pa, e.getArg! 5])
    if let some pb ← natPos? (e.getArg! 5) then return some (← mkAppM ``Nat.add_pos_right #[e.getArg! 4, pb])
    return none
  if e.isAppOfArity ``HPow.hPow 6 then
    let some pb ← natPos? (e.getArg! 4) | return none
    return some (← mkAppOptM ``Nat.pow_pos #[none, e.getArg! 5, pb])
  if e.hasLooseBVars || e.hasMVar then return none
  omegaProve (← mkAppM ``LT.lt #[mkNatLit 0, e])

def signGoal? (p : Expr) : MetaM (Option (Bool × Expr × Bool)) := do
  let p := p.consumeMData
  let isZero (x : Expr) : Bool := x.int? == some 0 || x.nat? == some 0
  if p.isAppOfArity ``LE.le 4 && isZero (p.getArg! 2) then return some (false, p.getArg! 3, ← isInt (p.getArg! 0))
  if p.isAppOfArity ``LT.lt 4 && isZero (p.getArg! 2) then return some (true, p.getArg! 3, ← isInt (p.getArg! 0))
  if p.isAppOfArity ``GE.ge 4 && isZero (p.getArg! 3) then return some (false, p.getArg! 2, ← isInt (p.getArg! 0))
  if p.isAppOfArity ``GT.gt 4 && isZero (p.getArg! 3) then return some (true, p.getArg! 2, ← isInt (p.getArg! 0))
  return none

def signClose (g : MVarId) : MetaM Bool := g.withContext do
  let p ← instantiateMVars (← g.getType)
  let some (strict, e, int) ← signGoal? p | return false
  if !int then
    unless strict && (← whnfR (← inferType e)).isConstOf ``Nat do return false
    let some pf ← natPos? e | return false
    g.assign pf
    return true
  let some (s, pf) ← sign? (← IO.mkRef {}) e | return false
  if strict && !s then return false
  let pf ← if !strict && s then mkAppM ``le_of_lt' #[pf] else pure pf
  unless ← isDefEq (← inferType pf) p do return false
  g.assign pf
  return true

inductive Shape where
  | closed
  | ring
  | nonlinear
  | none
  deriving BEq, Repr, Inhabited

partial def nonlinearTerm (e : Expr) : Bool :=
  let e := e.consumeMData
  if e.isAppOfArity ``HMul.hMul 6 then
    ((e.getArg! 4).int?.isNone && (e.getArg! 5).int?.isNone && (e.getArg! 4).nat?.isNone &&
      (e.getArg! 5).nat?.isNone) || nonlinearTerm (e.getArg! 4) || nonlinearTerm (e.getArg! 5)
  else if e.isAppOfArity ``HPow.hPow 6 then
    !(e.getArg! 4).isRawNatLit && (e.getArg! 4).int?.isNone
  else if e.isAppOfArity ``HAdd.hAdd 6 || e.isAppOfArity ``HSub.hSub 6 then
    nonlinearTerm (e.getArg! 4) || nonlinearTerm (e.getArg! 5)
  else if e.isAppOfArity ``Neg.neg 3 then nonlinearTerm (e.getArg! 2)
  else false

def relation? (p : Expr) : Option (Name × Expr × Expr × Expr) :=
  let p := p.consumeMData
  let p := if p.isAppOfArity ``Not 1 then p.appArg!.consumeMData else p
  if p.isAppOfArity ``Eq 3 || p.isAppOfArity ``Ne 3 then
    some (p.getAppFn.constName!, p.getArg! 0, p.getArg! 1, p.getArg! 2)
  else if p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``LT.lt 4 || p.isAppOfArity ``GE.ge 4 ||
      p.isAppOfArity ``GT.gt 4 then
    some (p.getAppFn.constName!, p.getArg! 0, p.getArg! 2, p.getArg! 3)
  else none

def shape (p : Expr) : MetaM Shape := do
  let p := p.consumeMData
  if p.isConstOf ``False then return .none
  if !p.hasFVar && !p.hasMVar then return .closed
  let some (rel, α, a, b) := relation? p | return .none
  unless ← isInt α do return .none
  unless nonlinearTerm a || nonlinearTerm b do return .none
  if rel == ``Eq && !p.isAppOfArity ``Not 1 then return .ring
  return .nonlinear

def decideClosed (g : MVarId) : MetaM Bool := do
  let p ← instantiateMVars (← g.getType)
  if p.hasFVar || p.hasMVar then return false
  let d ← mkDecide p
  let r ← withAtLeastTransparency .default <| whnf d
  unless r.isConstOf ``true do return false
  g.assign (mkApp3 (mkConst ``of_decide_eq_true) p d.appArg! (← mkEqRefl (mkConst ``true)))
  return true

def grindWith (cfg : Grind.Config) (g : MVarId) : MetaM Bool := do
  let s ← saveState
  try
    let params ← Grind.mkOnlyParams cfg
    let ok ← Grind.withProtectedMCtx cfg g fun g' => do
      let r ← Grind.main g' params
      return r.failure?.isNone
    unless ok do s.restore
    return ok
  catch _ =>
    s.restore
    return false

def liaCfg : Grind.Config := { ({} : Grind.CutsatConfig).toNoopConfig.toConfig with abstractProof := false }
def ringCfg : Grind.Config := { ({} : Grind.GrobnerConfig).toNoopConfig.toConfig with abstractProof := false }

def fact? (h : Expr) (ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.consumeMData
  let neg := ty.isAppOfArity ``Not 1
  let t := if neg then ty.appArg!.consumeMData else ty
  let some (rel, α, _, _) := relation? t | return none
  unless ← isInt α do return none
  if !neg && (rel == ``LE.le) && (t.getArg! 2).int? == some 0 then return some h
  if !neg && (rel == ``LT.lt) && (t.getArg! 2).int? == some 0 then
    return some (← mkAppM ``sub_one_nonneg #[h])
  match neg, rel with
  | false, ``LE.le => return some (← mkAppM ``nonneg_of_le #[h])
  | false, ``GE.ge => return some (← mkAppM ``nonneg_of_le #[h])
  | false, ``LT.lt => return some (← mkAppM ``sub_one_nonneg #[← mkAppM ``pos_of_lt #[h]])
  | false, ``GT.gt => return some (← mkAppM ``sub_one_nonneg #[← mkAppM ``pos_of_lt #[h]])
  | true, ``LE.le => return some (← mkAppM ``sub_one_nonneg #[← mkAppM ``pos_of_not_le #[h]])
  | true, ``GE.ge => return some (← mkAppM ``sub_one_nonneg #[← mkAppM ``pos_of_not_le #[h]])
  | true, ``LT.lt => return some (← mkAppM ``nonneg_of_not_lt #[h])
  | true, ``GT.gt => return some (← mkAppM ``nonneg_of_not_lt #[h])
  | _, _ => return none

def product (x y : Expr) : MetaM Expr := mkAppM ``Int.mul_nonneg #[x, y]

partial def squares (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  let acc := if e.isAppOfArity ``HMul.hMul 6 && e.getArg! 4 == e.getArg! 5 && !e.hasLooseBVars &&
      !acc.contains (e.getArg! 4) then acc.push (e.getArg! 4) else acc
  match e with
  | .app f a => squares a (squares f acc)
  | _ => acc

def arithHyp (ty : Expr) : MetaM Bool := do
  let ty := ty.consumeMData
  let t := if ty.isAppOfArity ``Not 1 then ty.appArg!.consumeMData else ty
  let some (_, α, _, _) := relation? t | return false
  let α ← whnfR α
  return α.isConstOf ``Int || α.isConstOf ``Nat

def pruneHyps (g : MVarId) : MetaM MVarId := g.withContext do
  let mut drop := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if (← isProp d.type) && !(← arithHyp (← instantiateMVars d.type)) then drop := drop.push d.fvarId
  g.tryClearMany drop

def assertProducts (g : MVarId) (pfs : Array Expr) : MetaM MVarId := do
  if pfs.isEmpty then return g
  let hs ← g.withContext <| pfs.mapM fun pf => do
    return ({ userName := `prod, type := ← inferType pf, value := pf } : Hypothesis)
  let (_, g) ← g.assertHypotheses hs
  return g

partial def casts (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  let acc := if e.isAppOfArity ``Nat.cast 3 && (e.getArg! 0).isConstOf ``Int && !e.hasLooseBVars &&
      !acc.contains (e.getArg! 2) then acc.push (e.getArg! 2) else acc
  match e with
  | .app f a => casts a (casts f acc)
  | _ => acc

def pairsOf (g : MVarId) (fs : Array Expr) (start : Nat) : MetaM (Array Expr) := g.withContext do
  let mut out := #[]
  for i in [start:fs.size] do
    for j in [i:fs.size] do
      out := out.push (← product fs[i]! fs[j]!)
  return out

partial def splitHyps (g : MVarId) (fuel : Nat := 64) : MetaM MVarId := g.withContext do
  if fuel == 0 then return g
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    if ty.isAppOfArity ``And 2 then
      let a := ty.getArg! 0
      let b := ty.getArg! 1
      let (_, g') ← g.assertHypotheses #[
        { userName := d.userName, type := a, value := mkApp3 (mkConst ``And.left) a b d.toExpr },
        { userName := d.userName, type := b, value := mkApp3 (mkConst ``And.right) a b d.toExpr }]
      return ← splitHyps (← g'.tryClear d.fvarId) (fuel - 1)
  return g

partial def nonlinearTerms (e : Expr) (acc : Array Expr := #[]) : Array Expr :=
  let e := e.consumeMData
  let isNl := !e.hasLooseBVars && !e.hasMVar &&
    ((e.isAppOfArity ``HMul.hMul 6 && nonlinearTerm e) ||
      (e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 5).nat?.isNone))
  let acc := if isNl && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => nonlinearTerms a (nonlinearTerms f acc)
  | _ => acc

def signFacts (g : MVarId) (ts : Array Expr) : MetaM (Array Expr) := g.withContext do
  let cache : SignCache ← IO.mkRef {}
  let mut out := #[]
  for t in ts do
    unless ← isInt (← inferType t) do continue
    if let some (strict, pf) ← sign? cache t then
      out := out.push (← if strict then mkAppM ``sub_one_nonneg #[pf] else pure pf)
  return out

def nlCore (g : MVarId) (maxFacts : Nat) (allPairs : Bool) : MetaM Bool := do
  let n0 ← g.withContext do return (← getLCtx).numIndices
  let target ← instantiateMVars (← g.getType)
  let some g ← g.falseOrByContra | return true
  let g ← splitHyps g
  let g ← pruneHyps g
  let sfs ← signFacts g (nonlinearTerms target)
  let (goalFact, facts, sqs, cs) ← g.withContext do
    let ds := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
    let mut fs : Array Expr := #[]
    let mut neg : Option Expr := none
    let mut sqs : Array Expr := #[]
    let mut cs : Array Expr := #[]
    for d in ds.reverse do
      let ty ← instantiateMVars d.type
      sqs := squares ty sqs
      cs := casts ty cs
      if let some f ← fact? d.toExpr ty then
        if d.index ≥ n0 && neg.isNone then neg := some f else fs := fs.push f
    return (neg, fs, sqs, cs)
  let castFacts ← g.withContext <| cs.mapM fun x => mkAppM ``Int.natCast_nonneg #[x]
  let mut seen : Array Expr := #[]
  let mut uniq : Array Expr := #[]
  for f in sfs ++ facts ++ castFacts do
    let ty ← g.withContext do instantiateMVars (← inferType f)
    unless seen.contains ty do
      seen := seen.push ty
      uniq := uniq.push f
  let facts := uniq.extract 0 maxFacts
  let sqPfs ← g.withContext <| sqs.mapM fun x => mkAppM ``mul_self_nonneg #[x]
  let s ← saveState
  if ← grindWith liaCfg (← assertProducts g sqPfs) then return true
  s.restore
  let (facts, first) ← match goalFact with
    | some neg => do
      let fs := #[neg] ++ facts
      let first ← g.withContext <| fs.mapM (product neg)
      if ← grindWith liaCfg (← assertProducts g (sqPfs ++ first)) then return true
      s.restore
      pure (fs, first)
    | none => pure (facts, #[])
  unless allPairs do return false
  let pairs ← pairsOf g facts (if first.isEmpty then 0 else 1)
  if pairs.isEmpty then return false
  grindWith liaCfg (← assertProducts g (sqPfs ++ first ++ pairs))

def nonlinear (g : MVarId) (maxFacts : Nat := 10) (allPairs : Bool := true) : MetaM Bool := do
  let t ← instantiateMVars (← g.getType)
  if let some (rel, α, a, b) := relation? t then
    if rel == ``Eq && !t.consumeMData.isAppOfArity ``Not 1 && (← isInt α) then
      let ga ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[a, b])
      let gb ← mkFreshExprSyntheticOpaqueMVar (← mkAppM ``LE.le #[b, a])
      unless ← nlCore ga.mvarId! maxFacts allPairs do return false
      unless ← nlCore gb.mvarId! maxFacts allPairs do return false
      g.assign (← mkAppM ``Int.le_antisymm #[ga, gb])
      return true
  nlCore g maxFacts allPairs

def safely (k : MetaM Bool) : MetaM Bool := do
  let s ← saveState
  try
    if ← k then return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

def hypsNonlinear (g : MVarId) : MetaM Bool := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (← arithHyp ty) && !(nonlinearTerms ty).isEmpty then return true
  return false

def intRel (p : Expr) : MetaM Bool := do
  let p := p.consumeMData
  if p.isConstOf ``False then return true
  let some (_, α, _, _) := relation? p | return false
  isInt α

def solve (g : MVarId) : MetaM Bool := safely do
  let (_, g) ← g.intros
  g.withContext do
    let p ← instantiateMVars (← g.getType)
    if (← signGoal? p).isSome then
      if ← signClose g then return true
    match ← shape p with
    | .closed => if ← decideClosed g then return true else grindWith liaCfg g
    | .ring => if ← grindWith ringCfg g then return true else nonlinear g
    | .nonlinear => nonlinear g
    | .none => if ← intRel p then nonlinear g else grindWith liaCfg g

end Vjl.Logic.Route
