/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean.Meta.Tactic.Delta
import Vjl.Proof.Logic.Command
import Vjl.Proof.Logic.Tactic

open Lean Meta Elab Tactic

namespace Vjl.Logic.Stage

@[app_unexpander Vjl.Contract.present]
def unexpandContractPresent : Lean.PrettyPrinter.Unexpander
  | `($_ $_ $display $_) => pure display
  | _ => throw ()

initialize invAttr : TagAttribute ←
  registerTagAttribute `vjl_inv "unfolded by `vjl_unfold` in hypotheses and in the goal"

def obl? (t : Expr) : Option (Expr × Expr × Expr) :=
  let t := t.consumeMData
  if t.isAppOfArity ``Obl 3 then some (t.getArg! 0, t.getArg! 1, t.getArg! 2) else none

def mkObl (k : Expr) (l : String) (p : Expr) : Expr := mkApp3 (mkConst ``Obl) k (mkStrLit l) p

def kindIs (k : Expr) (ns : List Name) : Bool :=
  match k.consumeMData.getAppFn with
  | .const n _ => ns.contains n
  | _ => false

def isInv (n : Name) : CoreM Bool := do
  let env ← getEnv
  return invAttr.hasTag env n || Cmd.isContract env n

def propStruct? (ty : Expr) : MetaM (Option (Name × Array Name)) := do
  let .const S _ := ty.getAppFn | return none
  if S == ``Iff || S == ``And then return none
  unless isStructure (← getEnv) S do return none
  unless ← isProp ty do return none
  return some (S, getStructureFields (← getEnv) S)

partial def conjuncts (p : Expr) : List Expr :=
  let p := p.consumeMData
  if p.isAppOfArity ``And 2 then p.getArg! 0 :: conjuncts (p.getArg! 1) else [p]

def parts (h ty : Expr) (name : Name) : MetaM (Option (Array (Name × Expr × Expr))) := do
  let ty := (← instantiateMVars ty).consumeMData
  if ty.isAppOfArity ``Vjl.Contract.present 3 then return some #[(name, ty.getArg! 1, h)]
  if ty.isAppOfArity ``And 2 then
    if VC.accessible name then
      return some ((VC.andParts ty h).mapIdx fun i (t, v) => (Name.mkSimple (VC.nameStr name ++ VC.subscript (i + 1)), t, v))
    let a := ty.getArg! 0
    let b := ty.getArg! 1
    return some #[(name, a, mkApp3 (mkConst ``And.left) a b h), (name, b, mkApp3 (mkConst ``And.right) a b h)]
  if let some (_, fs) ← propStruct? ty then
    let mut out := #[]
    for f in fs do
      let p ← mkProjection h f
      out := out.push (f, (← instantiateMVars (← inferType p)).headBeta, p)
    return some out
  if let .const c _ := ty.getAppFn then
    if ← isInv c then
      if let some ty' ← unfoldDefinition? ty then return some #[(name, ty'.headBeta, h)]
  return none

partial def unfoldHyps (g : MVarId) : MetaM MVarId := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    if let some ps ← parts d.toExpr d.type d.userName then
      let hs := ps.map fun (n, t, v) => ({ userName := n, type := t, value := v } : Hypothesis)
      let (_, g') ← g.assertHypotheses hs
      let g' ← g'.tryClear d.fvarId
      return ← unfoldHyps g'
  return g

theorem bool_false_of {b : Bool} (h : ¬b = true) : b = false := by cases b <;> simp_all
theorem bool_true_of {b : Bool} (h : ¬b = false) : b = true := by cases b <;> simp_all

def knownPrem? (self : FVarId) (p : Expr) : MetaM (Option Expr) := do
  let p := (← instantiateMVars p).consumeMData
  let mut neg? : Option (Name × Expr) := none
  if p.isAppOfArity ``Eq 3 && (p.getArg! 0).isConstOf ``Bool then
    let c := (p.getArg! 2).consumeMData
    let other := if c.isConstOf ``Bool.false then some (``Bool.true, ``bool_false_of)
      else if c.isConstOf ``Bool.true then some (``Bool.false, ``bool_true_of) else none
    if let some (o, lem) := other then
      neg? := some (lem, mkNot (← mkEq (p.getArg! 1) (mkConst o)))
  if neg?.isNone then return none
  for d in ← getLCtx do
    if d.isImplementationDetail || d.fvarId == self then continue
    let t := (← instantiateMVars d.type).consumeMData
    if t == p then return some d.toExpr
    if let some (lem, q) := neg? then
      if t == q then return some (mkApp2 (mkConst lem) (p.getArg! 1) d.toExpr)
  return none

def trivialPrem? (p : Expr) : MetaM (Option Bool) := do
  let p := (← instantiateMVars p).consumeMData
  if p.isConstOf ``True then return some true
  if p.isAppOfArity ``Eq 3 then
    let a := (p.getArg! 1).consumeMData
    let b := (p.getArg! 2).consumeMData
    if a == b then return some true
    if (a.isConstOf ``Bool.true && b.isConstOf ``Bool.false) || (a.isConstOf ``Bool.false && b.isConstOf ``Bool.true) then
      return some false
  return none

def mpHyps (g : MVarId) : MetaM MVarId := do
  let mut g := g
  let ds ← g.withContext do return (← getLCtx).decls.toList.filterMap id
  for d in ds do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    let .forallE _ a b _ := ty | continue
    if b.hasLooseBVars then continue
    let keep ← g.withContext do
      unless ← isProp a do return none
      match ← trivialPrem? a with
      | some true =>
        let pf ← if (a.consumeMData).isConstOf ``True then pure (mkConst ``True.intro)
          else mkEqRefl (a.consumeMData.getArg! 1)
        return some (some (b, mkApp d.toExpr pf))
      | some false => return none
      | none =>
        match ← knownPrem? d.fvarId a with
        | some pf => return some (some (b, mkApp d.toExpr pf))
        | none => return none
    if let some (some (b, pf)) := keep then
      let (_, g') ← g.assertHypotheses #[{ userName := d.userName.appendAfter "'", type := b, value := pf }]
      g := g'
  return g

def simpHyps (g : MVarId) : MetaM MVarId := do
  let g ← mpHyps g
  unfoldHyps g

def tagOf (g : MVarId) : MetaM String := return VC.newName (← g.getTag)

def andIntros (p : Expr) : List Expr → Expr
  | [m] => m
  | m :: ms =>
    let p := p.consumeMData
    mkApp4 (mkConst ``And.intro) (p.getArg! 0) (p.getArg! 1) m (andIntros (p.getArg! 1) ms)
  | [] => mkConst ``True.intro

partial def splitTarget (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let goalName ← g.getTag
  let (k?, label, p) ← match obl? t with
    | some (k, l, p) => pure (some k, (← VC.evalStr l).getD (VC.newName goalName), p)
    | none => pure (none, VC.newName goalName, t)
  let tag := if goalName.isAnonymous then Name.mkSimple (VC.caseLabel label) else goalName
  let wrap (l : String) (q : Expr) : Expr := match k? with
    | some k => mkObl k l q
    | none => q
  if p.isAppOfArity ``Vjl.Contract.present 3 then
    return ← splitTarget (← g.replaceTargetDefEq (wrap label (p.getArg! 1)))
  let userKind := match k? with
    | some k => kindIs k [``Kind.inv, ``Kind.post, ``Kind.pre]
    | none => true
  let p := p.consumeMData
  if userKind && p.isAppOfArity ``And 2 then
    let cs := conjuncts p
    let mut gs := #[]
    let mut out : List MVarId := []
    for (c, i) in cs.zipIdx do
      let m ← mkFreshExprSyntheticOpaqueMVar (wrap s!"{label}.{i + 1}" c) (VC.extendTag tag s!".{i + 1}")
      gs := gs.push m
      let inv ← match c.consumeMData.getAppFn with
        | .const n _ => isInv n
        | _ => pure false
      if inv then out := out ++ (← splitTarget m.mvarId!) else out := out ++ [m.mvarId!]
    g.assign (andIntros p gs.toList)
    return out
  if let some (S, fs) ← propStruct? p then
    let ctor := (getStructureCtor (← getEnv) S)
    let us := p.getAppFn.constLevels!
    let mut e := mkAppN (mkConst ctor.name us) p.getAppArgs
    let mut gs := #[]
    for f in fs do
      let .forallE _ ty _ _ ← whnf (← inferType e) | throwError "vjl_unfold: unexpected constructor type"
      let m ← mkFreshExprSyntheticOpaqueMVar (wrap s!"{label}.{f}" ty) (VC.extendTag tag s!".{f}")
      gs := gs.push m
      e := mkApp e m
    g.assign e
    let mut out : List MVarId := []
    for m in gs do
      let ty := (← instantiateMVars (← inferType m)).consumeMData
      let ty := match obl? ty with
        | some (_, _, q) => q.consumeMData
        | none => ty
      let nested ← match ty.getAppFn with
        | .const n _ => do pure ((← propStruct? ty).isSome || (← isInv n))
        | _ => pure false
      if nested && userKind then out := out ++ (← splitTarget m.mvarId!) else out := out ++ [m.mvarId!]
    return out
  if let .const c _ := p.getAppFn then
    if ← isInv c then
      if let some p' ← unfoldDefinition? p then
        return ← splitTarget (← g.replaceTargetDefEq (wrap label p'.headBeta))
  return [g]

initialize presenter : IO.Ref (Bool → Bool → MVarId → MetaM MVarId) ← IO.mkRef fun _ _ g => pure g

def unfold (g : MVarId) : MetaM (List MVarId) := do
  let present ← presenter.get
  let g ← present true false (← unfoldHyps g)
  (← splitTarget g).mapM (present false true)

elab "vjl_unfold" : tactic => do
  let gs ← unfold (← getMainGoal)
  replaceMainGoal gs

end Vjl.Logic.Stage
