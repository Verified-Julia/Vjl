/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage.Refinement

open Lean Meta Elab Tactic

namespace Vjl.Logic.Verify

theorem forall_lt_zero {P : Nat → Prop} : ∀ k, k < 0 → P k := fun _ h => absurd h (Nat.not_lt_zero _)

theorem forall_lt_succ {n : Nat} {P : Nat → Prop} (h0 : P 0) (hs : ∀ k, k < n → P (k + 1)) :
    ∀ k, k < n + 1 → P k
  | 0, _ => h0
  | k + 1, h => hs k (Nat.lt_of_succ_lt_succ h)

theorem forall_mem_nil {α : Type} {P : α → Prop} : ∀ x ∈ ([] : List α), P x :=
  fun _ h => absurd h List.not_mem_nil

theorem forall_mem_cons {α : Type} {P : α → Prop} {a : α} {l : List α} (ha : P a) (hl : ∀ x ∈ l, P x) :
    ∀ x ∈ a :: l, P x :=
  List.forall_mem_cons.mpr ⟨ha, hl⟩

theorem IsVec.length_range {α : Type} {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H : IsVec h r enc ok xs element) : IntTy.i64.InRange xs.length := H.2.2

theorem IsVecVec.length_range {α : Type} {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value}
    {ok : α → Prop} {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) : IntTy.i64.InRange xss.length :=
  H.2.2.1

theorem isVec_alloc {α : Type} {h : Heap} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (h1 : ∀ x ∈ xs, ok x) (h2 : IntTy.i64.InRange xs.length) :
    IsVec (h ++ [.vec (xs.map enc) element]) h.length enc ok xs element :=
  ⟨by simp, h1, h2⟩

def simpUnfolds : CoreM (Name → Bool) := do
  let some ext ← getSimpExtension? `vjl_simp | return fun _ => false
  let s ← ext.getTheorems
  return fun n => s.isDeclToUnfold n

partial def wstep (vs : Name → Bool) (e : Expr) (fuel : Nat := 64) : MetaM Expr := do
  let e ← whnfCore e
  if fuel == 0 then return e
  match e.getAppFn with
  | .const c _ =>
    unless unfoldable c || vs c do return e
    match ← withTransparency .default (unfoldDefinition? e) with
    | some e' => wstep vs e'.headBeta (fuel - 1)
    | none => return e
  | .proj s i b =>
    let b' ← wstep vs b (fuel - 1)
    if b' == b then return e
    let e' := mkAppN (.proj s i b') e.getAppArgs
    let e'' ← whnfCore e'
    if e'' == e' then return e
    wstep vs e'' (fuel - 1)
  | _ => return e

def wstepProp (vs : Name → Bool) (ty : Expr) : MetaM Expr := do
  let ty ← wstep vs (← instantiateMVars ty)
  if ty.isAppOfArity ``Eq 3 then
    return mkApp3 (.const ``Eq ty.getAppFn.constLevels!) (ty.getArg! 0) (← wstep vs (ty.getArg! 1))
      (← wstep vs (ty.getArg! 2))
  return ty

partial def normDeep (vs : Name → Bool) (e : Expr) : MetaM Expr := do
  let e ← wstep (fun n => vs n || n == ``IsVec || n == ``IsVecVec) e
  match e with
  | .forallE n t b bi =>
    let t' ← if ← isProp t then normDeep vs t else pure t
    withLocalDecl n bi t' fun x => do mkForallFVars #[x] (← normDeep vs (b.instantiate1 x))
  | _ =>
    if e.isAppOfArity ``And 2 || e.isAppOfArity ``Or 2 || e.isAppOfArity ``Iff 2 then
      return mkApp2 e.appFn!.appFn! (← normDeep vs (e.getArg! 0)) (← normDeep vs (e.getArg! 1))
    if e.isAppOfArity ``Not 1 then return mkApp (mkConst ``Not) (← normDeep vs e.appArg!)
    if e.isAppOfArity ``Exists 2 then
      if let .lam n t b bi := e.getArg! 1 then
        let body ← withLocalDecl n bi t fun x => do mkLambdaFVars #[x] (← normDeep vs (b.instantiate1 x))
        return mkApp2 e.appFn!.appFn! (e.getArg! 0) body
    return e

def memFact (g : MVarId) (h : FVarId) : MetaM MVarId := g.withContext do
  let ty := (← instantiateMVars (← h.getType)).consumeMData
  let pf? ← if ty.isAppOfArity ``Membership.mem 5 && (ty.getArg! 3).consumeMData.isAppOfArity ``irange 2 then
      let r := (ty.getArg! 3).consumeMData
      some <$> mkAppM ``Iff.mp #[← mkAppOptM ``mem_irange #[ty.getArg! 4, r.getArg! 0, r.getArg! 1], mkFVar h]
    else if ty.isAppOfArity ``IsVec 7 then some <$> mkAppM ``IsVec.length_range #[mkFVar h]
    else if ty.isAppOfArity ``IsVecVec 8 then some <$> mkAppM ``IsVecVec.length_range #[mkFVar h]
    else pure none
  let some pf := pf? | return g
  let (_, g) ← g.assertHypotheses #[{ userName := `hfact, type := ← inferType pf, value := pf }]
  return g

def hypIds (g : MVarId) : MetaM (List FVarId) := g.withContext do
  return (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail) |>.map (·.fvarId)

def memFacts (g : MVarId) (old : List FVarId := []) : MetaM MVarId := do
  let mut g := g
  for h in ← hypIds g do
    unless old.contains h do g ← memFact g h
  return g

def prepareFacts (g : MVarId) (old : List FVarId) : MetaM (Option MVarId) := do
  let some g ← prepare g | return none
  return some (← memFacts g old)

def headUnfold (vs : Name → Bool) (c : Name) : MetaM Bool := do
  if vs c || c == ``IsVec || c == ``IsVecVec || c == ``IsMut || c == ``Frame then return true
  if (← isInstance c) || (← getProjectionFnInfo? c).isSome then return false
  let some m := (← getEnv).getModuleIdxFor? c | return true
  let mod := (← getEnv).header.moduleNames[m.toNat]!
  return ![`Init, `Std, `Lean, `Vjl, `Mathlib].any (·.isPrefixOf mod)

def finiteForall? (t : Expr) : MetaM (Option (List Name)) := do
  let .forallE _ a b _ := t | return none
  let .forallE _ c _ _ := b | return none
  let c := c.consumeMData
  if (← whnfR a).isConstOf ``Nat && c.isAppOfArity ``LT.lt 4 && (c.getArg! 2).isBVar then
    let n := c.getArg! 3
    if n.hasLooseBVars || n.hasFVar then return none
    return some [``forall_lt_zero, ``forall_lt_succ]
  if c.isAppOfArity ``Membership.mem 5 && (c.getArg! 4).isBVar then
    let l := c.getArg! 3
    if l.hasLooseBVars then return none
    let l ← whnfD l
    if l.isAppOfArity ``List.nil 1 then return some [``forall_mem_nil]
    if l.isAppOfArity ``List.cons 3 then return some [``forall_mem_cons]
  return none

def buildLemmas : List Name := [``Frame.refl, ``Frame.push, ``isVec_alloc, ``IsVec.new, ``IsVecVec.new]

def runDecide (g : MVarId) : TacticM Bool := do
  let gs ← Term.withoutErrToSorry <| withoutRecover <| Tactic.run g (evalTactic (← `(tactic| decide)))
  return gs.isEmpty

partial def wgo (E : Stage.Closer) (vs : Name → Bool) (fuel : Nat) (g : MVarId) : TacticM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t' ← wstepProp vs t
  if t'.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return true
  if t'.isAppOfArity ``And 2 then
    let a ← mkFreshExprSyntheticOpaqueMVar (t'.getArg! 0)
    let b ← mkFreshExprSyntheticOpaqueMVar (t'.getArg! 1)
    g.assign (mkApp4 (mkConst ``And.intro) (t'.getArg! 0) (t'.getArg! 1) a b)
    unless ← wgo E vs fuel a.mvarId! do return false
    return ← wgo E vs fuel b.mvarId!
  if t'.isAppOfArity ``Exists 2 then
    if ← isProp (t'.getArg! 0) then
      let a ← mkFreshExprSyntheticOpaqueMVar (t'.getArg! 0)
      unless ← wgo E vs fuel a.mvarId! do return false
      let a ← instantiateMVars a
      let b ← mkFreshExprSyntheticOpaqueMVar ((t'.getArg! 1).beta #[a]).headBeta
      g.assign (mkApp4 (.const ``Exists.intro t'.getAppFn.constLevels!) (t'.getArg! 0) (t'.getArg! 1) a b)
      return ← wgo E vs fuel b.mvarId!
  let attempt (k : TacticM Bool) : TacticM Bool := Stage.bounded do
    let s ← saveState
    try
      if ← k then return true
      s.restore
      return false
    catch _ =>
      s.restore
      return false
  if t'.isForall then
    if let some lems ← finiteForall? t' then
      for lem in lems do
        if ← attempt (do
            let gs ← (← g.replaceTargetDefEq t').apply (← mkConstWithFreshMVarLevels lem)
            gs.allM (wgo E vs fuel)) then return true
    let old ← hypIds g
    let (_, g') ← (← g.replaceTargetDefEq t').intro1P
    let some g' ← prepareFacts g' old | return true
    return ← wgo E vs fuel g'
  if ← attempt (do g.assign (← atom t'); return true) then return true
  if let .const c _ := t'.getAppFn then
    for lem in buildLemmas do
      let some ci := (← getEnv).find? lem | continue
      let concl := ci.type.getForallBody
      unless concl.getAppFn.constName? == some c do continue
      if ← attempt (do
          let gs ← (← g.replaceTargetDefEq t').apply (← mkConstWithFreshMVarLevels lem)
          gs.allM (wgo E vs fuel)) then return true
  if !t'.hasFVar && !t'.hasExprMVar then
    if ← attempt (do runDecide (← g.replaceTargetDefEq (← normDeep vs t'))) then return true
  if ← attempt (Stage.close1 E g) then return true
  if t'.isAppOfArity ``Or 2 then
    for (c, side) in [(``Or.inl, t'.getArg! 0), (``Or.inr, t'.getArg! 1)] do
      if ← attempt (do
          let m ← mkFreshExprSyntheticOpaqueMVar side
          g.assign (mkApp3 (mkConst c) (t'.getArg! 0) (t'.getArg! 1) m)
          wgo E vs fuel m.mvarId!) then return true
  if fuel > 0 && t'.getAppFn.isConst && (← headUnfold vs t'.getAppFn.constName!) then
    if let some t'' ← unfoldDefinition? t' then
      return ← attempt (do wgo E vs (fuel - 1) (← g.replaceTargetDefEq t''.headBeta))
  return false

def witness (g : MVarId) (lemmas : Array Expr) (fuel : Nat := 6) : TacticM Bool := do
  let E ← Stage.mkCloser lemmas
  let vs ← simpUnfolds
  let s ← saveState
  let (_, g') ← g.intros
  let some g' ← prepareFacts g' [] | return true
  if ← wgo E vs fuel g' then return true
  s.restore
  return false

syntax (name := witnessTac) "vjl_witness" (" [" term,* "]")? : tactic

@[tactic witnessTac] def evalWitness : Tactic := fun stx => do
  let ls ← Stage.elabLemmas (Stage.lemmaArgs stx[1])
  let g ← getMainGoal
  unless ← witness g ls do throwError "vjl_witness: cannot prove{indentExpr (← g.getType)}"
  replaceMainGoal []

end Vjl.Logic.Verify
