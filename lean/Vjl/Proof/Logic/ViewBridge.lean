/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Command

open Lean Meta

namespace Vjl.Logic.ViewBridge

theorem mapView {h : Heap} {r : Nat} {e : Ty} {encode : α → Value} {valid : α → Prop} {xs : List α}
    (encode' : β → Value) (valid' : β → Prop) (f : α → β) (view : IsVec h r encode valid xs e)
    (same : ∀ x, encode' (f x) = encode x) (ok : ∀ x, valid x → valid' (f x)) :
    IsVec h r encode' valid' (xs.map f) e := by
  refine ⟨?_, ?_, by simpa only [List.length_map] using view.2.2⟩
  · rw [view.1, List.map_map]
    congr 2
    exact List.map_congr_left (fun x _ => (same x).symm)
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
    exact ok x (view.2.1 x hx)

theorem mapRows {h : Heap} {r : Nat} {e : Ty} {refs : List Nat} {encode : α → Value}
    {valid : α → Prop} {xss : List (List α)} (encode' : β → Value) (valid' : β → Prop)
    (f : α → β) (view : IsVecVec h r refs encode valid xss e)
    (same : ∀ x, encode' (f x) = encode x) (ok : ∀ x, valid x → valid' (f x)) :
    IsVecVec h r refs encode' valid' (xss.map (List.map f)) e := by
  refine ⟨view.1, by simpa using view.2.1, by simpa using view.2.2.1, ?_⟩
  intro i hi
  have inside : i < xss.length := by simpa using hi
  simpa only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem inside,
    Option.map_some, Option.getD_some] using mapView _ _ _ (view.2.2.2 i inside) same ok

partial def pack (t x : Expr) : MetaM Expr := do
  let t ← whnf t
  match t.getAppFn.constName? with
  | some ``Ty.tagged => pack t.appArg! x
  | some ``Ty.struct | some ``Ty.tuple | some ``Ty.mstruct =>
    let fields ← Cmd.elems t.appArg!
    let mut tail := x
    let mut parts := #[]
    for i in [:fields.size] do
      let part ← if i + 1 == fields.size then pure tail else mkAppM ``Prod.fst #[tail]
      parts := parts.push (← pack fields[i]! part)
      if i + 1 < fields.size then tail ← mkAppM ``Prod.snd #[tail]
    parts.foldrM (fun y ys => mkAppM ``Prod.mk #[y, ys]) (mkConst ``Unit.unit)
  | some ``Ty.vec | some ``Ty.list | some ``Ty.vecvec =>
    unless ← Cmd.needsConv t.appArg! do return x
    let entry := if t.isAppOf ``Ty.vecvec then mkApp (mkConst ``Ty.vec) t.appArg! else t.appArg!
    let list ← whnfD (← inferType x)
    let f ← withLocalDeclD `y list.appArg! fun y => do mkLambdaFVars #[y] (← pack entry y)
    mkAppM ``List.map #[f, x]
  | _ => return x

partial def validProof (goal : Expr) (facts : List Expr) : MetaM Expr := do
  for fact in facts do
    if ← isDefEq (← inferType fact) goal then return fact
  let g ← whnfD goal
  if g.isConstOf ``True then return mkConst ``True.intro
  if g.isAppOfArity ``And 2 then
    return ← mkAppM ``And.intro #[← validProof (g.getArg! 0) facts, ← validProof (g.getArg! 1) facts]
  let fact :: more := facts | failure
  let p ← whnfD (← inferType fact)
  if p.isAppOfArity ``And 2 then
    return ← validProof goal ((← mkAppM ``And.left #[fact]) :: (← mkAppM ``And.right #[fact]) :: more)
  validProof goal more

def transport (target source h : Expr) : MetaM Expr := do
  let target := target.consumeMData
  let rows := target.isAppOfArity ``IsVecVec 8
  unless rows || target.isAppOfArity ``IsVec 7 do failure
  unless source.getAppFn == target.getAppFn do failure
  let offset := if rows then 4 else 3
  let src := source.getArg! offset
  let dst := target.getArg! offset
  let toInternal := !src.isAppOf ``Ty.enc
  let internal := if toInternal then dst else src
  unless internal.isAppOfArity ``Ty.enc 1 do failure
  let element := internal.appArg!
  unless ← Cmd.needsConv element do failure
  let forward := if toInternal then pack else Cmd.conv
  let f ← withLocalDeclD `x (source.getArg! 0) fun x => do mkLambdaFVars #[x] (← forward element x)
  let srcOk := source.getArg! (offset + 1)
  let dstOk := target.getArg! (offset + 1)
  let (same, ok) ← withLocalDeclD `x (source.getArg! 0) fun x => do
    let y := f.beta #[x]
    unless ← isDefEq (mkApp dst y) (mkApp src x) do failure
    let same ← mkLambdaFVars #[x] (← mkEqRefl (mkApp src x))
    let ok ← withLocalDeclD `hx (mkApp srcOk x) fun hx => do
      mkLambdaFVars #[x, hx] (← validProof (mkApp dstOk y) [hx])
    pure (same, ok)
  let proof ← mkAppM (if rows then ``mapRows else ``mapView) #[dst, dstOk, f, h, same, ok]
  unless ← isDefEq (← inferType proof) target do failure
  return proof

def find (goal : Expr) : MetaM Expr := do
  unless goal.isAppOf ``IsVec || goal.isAppOf ``IsVecVec do failure
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let s ← saveState
    try return ← transport goal (← instantiateMVars d.type) d.toExpr
    catch _ => s.restore
  failure

end Vjl.Logic.ViewBridge
