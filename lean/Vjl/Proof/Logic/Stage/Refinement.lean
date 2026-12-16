/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage
import Vjl.Proof.Logic.Bridge
import Vjl.Proof.Logic.ViewBridge

open Lean Meta Elab Tactic

namespace Vjl.Logic.Verify

def unfoldable (n : Name) : Bool :=
  (`Vjl.Logic).isPrefixOf n || (`Vjl.View).isPrefixOf n || (`Vjl.Fields).isPrefixOf n ||
  n == ``Vjl.FnSpec.pre || n == ``Vjl.FnSpec.post || n == ``Vjl.IsMut || n == ``Vjl.Contract.present ||
  match n with
  | .str _ s => s == "spec" || s == "tspec" || s == "sig" || s == "tannot" || s == "requires" || s == "ensures"
  | _ => false

def step (e : Expr) : MetaM Expr :=
  withTransparency .default <| withCanUnfoldPred (fun _ i => pure (unfoldable i.name)) <| whnf e

def stepProp (ty : Expr) : MetaM Expr := do
  let ty ← step (← instantiateMVars ty)
  if ty.isAppOfArity ``Eq 3 then
    return mkApp3 (.const ``Eq ty.getAppFn.constLevels!) (ty.getArg! 0) (← step (ty.getArg! 1)) (← step (ty.getArg! 2))
  return ty

def isTuple (t : Expr) : MetaM Bool := do
  let t ← whnfD (← instantiateMVars t)
  return t.isAppOfArity ``Prod 2 || t.isConstOf ``Unit || t.isAppOfArity ``PUnit 0

def tryCases (g : MVarId) (h : FVarId) : MetaM (Option (Array MVarId)) := do
  let s ← saveState
  try
    let gs ← g.cases h
    return some (gs.map (·.mvarId))
  catch _ =>
    s.restore
    return none

partial def destructAll (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ← isProp ty then
      let ty' ← stepProp ty
      if ty'.isConstOf ``True then
        return ← destructAll (← g.clear d.fvarId)
      if ty'.isAppOfArity ``Exists 2 || ty'.isAppOfArity ``And 2 || ty'.isConstOf ``False ||
          ty'.isAppOfArity ``Eq 3 then
        let s ← saveState
        let rowsLemma := if ty.isAppOf ``IsMut then some ``dictCell_rows
          else if ty.isAppOfArity ``Ty.Holds 4 && (ty.getArg! 1).isAppOf ``Ty.mstruct then
            some ``dictCell_from_typed
          else none
        let g ← match rowsLemma with
          | none => pure g
          | some lemma => do
            try
              let pf ← mkAppM lemma #[d.toExpr]
              pure (← (← g.assert `dict_rows (← inferType pf) pf).intro1P).2
            catch _ =>
              s.restore
              pure g
        let g' ← g.replaceLocalDeclDefEq d.fvarId ty'
        match ← tryCases g' d.fvarId with
        | some #[] => return none
        | some #[g''] => return ← destructAll g''
        | _ => s.restore
    else if ← isTuple ty then
      if d.isLet then continue
      match ← tryCases g d.fvarId with
      | some #[g''] => return ← destructAll g''
      | _ => pure ()
  return some g

def encTy? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Ty.enc 1 then some e.appArg! else none

def unifyVecs (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let ds := (← getLCtx).decls.toList.filterMap id |>.filter (!·.isImplementationDetail)
  for d1 in ds do
    let t1 ← instantiateMVars d1.type
    let isV := t1.isAppOfArity ``IsVec 7
    let isVV := t1.isAppOfArity ``IsVecVec 8
    unless isV || isVV do continue
    let encArg := if isV then 3 else 4
    let some t := encTy? (t1.getArg! encArg) | continue
    for d2 in ds do
      if d2.fvarId == d1.fvarId then continue
      let t2 ← instantiateMVars d2.type
      unless t2.getAppFn == t1.getAppFn && t2.getAppNumArgs == t1.getAppNumArgs do continue
      unless t2.getArg! 1 == t1.getArg! 1 && t2.getArg! 2 == t1.getArg! 2 do continue
      let content := t1.getAppNumArgs - 2
      unless ← isDefEq (t2.getArg! (content + 1)) (t1.getArg! (content + 1)) do continue
      if t2.getArg! content == t1.getArg! content && (isV || t2.getArg! 3 == t1.getArg! 3) then continue
      let s ← saveState
      try
        let inj := mkApp (mkConst ``Ty.enc_inj) t
        let pf ← mkAppM (if isV then ``IsVec.unique else ``IsVecVec.unique) #[inj, d2.toExpr, d1.toExpr]
        let ty ← inferType pf
        let (_, g') ← (← g.assert `huniq ty pf).intro1P
        return ← destructAll g'
      catch _ =>
        s.restore
  return some g

def encodedAs (t other : Expr) : MetaM (Option Expr) := do
  let y ← mkFreshExprMVar (← mkAppM ``Ty.M #[t])
  unless ← isDefEq other (mkApp2 (mkConst ``Ty.enc) t y) do return none
  let y ← instantiateMVars y
  if y.hasExprMVar then return none
  return some y

def unifyEncs (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    unless ty.isAppOfArity ``Eq 3 do continue
    let a := (ty.getArg! 1).consumeMData
    let b := (ty.getArg! 2).consumeMData
    let (enc, other, flip) := if a.isAppOfArity ``Ty.enc 2 then (a, b, false) else (b, a, true)
    unless enc.isAppOfArity ``Ty.enc 2 do continue
    let t := enc.getArg! 0
    let x := enc.getArg! 1
    let s ← saveState
    try
      let some y ← encodedAs t other | s.restore; continue
      if x == y then s.restore; continue
      unless x.isFVar || y.isFVar do s.restore; continue
      let (l, r) := if flip then (y, x) else (x, y)
      let typed ← mkEq (mkApp2 (mkConst ``Ty.enc) t l) (mkApp2 (mkConst ``Ty.enc) t r)
      let pf := mkApp4 (mkConst ``Ty.enc_inj) t l r (← mkExpectedTypeHint d.toExpr typed)
      let (h, g') ← (← g.assert `henc (← mkEq l r) pf).intro1P
      let some g'' ← tryCases g' h | s.restore; continue
      let #[g''] := g'' | s.restore; continue
      return ← destructAll g''
    catch _ => s.restore
  return some g

def cellRows? (ty : Expr) : Option (Expr × Expr) :=
  let ty := ty.consumeMData
  if !ty.isAppOfArity ``Eq 3 then none else
  let rhs := (ty.getArg! 2).consumeMData
  if !rhs.isAppOfArity ``Option.some 2 then none else
  let cell := rhs.appArg!.consumeMData
  if !cell.isAppOfArity ``Obj.mut 2 then none else
  let fields := cell.appArg!.consumeMData
  if fields.isAppOfArity ``Ty.encs 2 then some (ty.getArg! 1, fields.appArg!) else none

def slotParts (slot : Expr) : Option (Expr × Expr) :=
  let slot := slot.consumeMData
  if slot.isAppOfArity ``GetElem?.getElem? 7 then some (slot.getArg! 5, slot.getArg! 6) else none

partial def cellNotMem (cell r mods : Expr) : MetaM Expr := do
  let m ← whnfD mods
  if m.isAppOfArity ``List.nil 1 then return ← mkAppOptM ``List.not_mem_nil #[none, r]
  unless m.isAppOfArity ``List.cons 3 do failure
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless (← instantiateMVars d.type).consumeMData.isAppOfArity ``IsVec 7 do continue
    let s ← saveState
    try
      let ne ← mkAppM ``Ne.symm #[← mkAppM ``IsVec.ne_of_mut #[d.toExpr, cell]]
      if ← isDefEq (← inferType ne) (← mkAppM ``Ne #[r, m.getArg! 1]) then
        return ← mkAppM ``List.not_mem_cons_of_ne_of_not_mem #[ne, ← cellNotMem cell r (m.getArg! 2)]
      s.restore
    catch _ => s.restore
  failure

def cellAgreement (d1 d2 : LocalDecl) (slot1 slot2 : Expr) : MetaM Expr := do
  if slot1 == slot2 then return ← mkAppM ``dictCell_unique #[d1.toExpr, d2.toExpr]
  let some (h1, r1) := slotParts slot1 | failure
  let some (h2, r2) := slotParts slot2 | failure
  unless r1 == r2 do failure
  for dF in ← getLCtx do
    if dF.isImplementationDetail then continue
    let tF ← instantiateMVars dF.type
    unless tF.isAppOfArity ``Frame 3 && tF.getArg! 0 == h1 && tF.getArg! 1 == h2 do continue
    let s ← saveState
    try
      let hr ← cellNotMem d1.toExpr r1 (tF.getArg! 2)
      return ← mkAppM ``dictCell_frame #[dF.toExpr, hr, d1.toExpr, d2.toExpr]
    catch _ => s.restore
  failure

def unifyCells (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let mut cells := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if let some (slot, rows) := cellRows? (← instantiateMVars d.type) then
      cells := cells.push (d, slot, rows)
  for (d1, slot1, rows1) in cells do
    for (d2, slot2, rows2) in cells do
      if d1.fvarId == d2.fvarId || rows1 == rows2 then continue
      let s ← saveState
      try
        let pf ← cellAgreement d1 d2 slot1 slot2
        let (h, g') ← (← g.assert `hcell (← inferType pf) pf).intro1P
        let some gs ← tryCases g' h | s.restore; continue
        let #[g''] := gs | s.restore; continue
        return ← destructAll g''
      catch _ => s.restore
  return some g

partial def prepare (g : MVarId) (fuel : Nat := 8) : MetaM (Option MVarId) := do
  let some g ← destructAll g | return none
  if fuel == 0 then return some g
  let n := (← g.withContext getLCtx).numIndices
  let some g₁ ← unifyEncs g | return none
  let some g₂ ← unifyVecs g₁ | return none
  let some g' ← unifyCells g₂ | return none
  if (← g'.withContext getLCtx).numIndices == n && g' == g then return some g
  prepare g' (fuel - 1)

partial def skeleton (ty : Expr) : MetaM Expr := do
  let t ← whnfD (← instantiateMVars ty)
  if t.isAppOfArity ``Prod 2 then
    let a ← skeleton (t.getArg! 0)
    let b ← skeleton (t.getArg! 1)
    return mkApp4 (.const ``Prod.mk t.getAppFn.constLevels!) (t.getArg! 0) (t.getArg! 1) a b
  if t.isConstOf ``Unit then return mkConst ``Unit.unit
  if t.isAppOfArity ``PUnit 0 then return .const ``PUnit.unit t.getAppFn.constLevels!
  mkFreshExprMVar ty

partial def notMem (hv r mods : Expr) : MetaM Expr := do
  let m ← whnfD mods
  if m.isAppOfArity ``List.nil 1 then return ← mkAppOptM ``List.not_mem_nil #[none, r]
  unless m.isAppOfArity ``List.cons 3 do throwError "vjl_bridge: cannot show {r} ∉ {mods}"
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    for lemma in [``IsVec.ne_of_isMut, ``IsVec.ne_of_mut, ``IsVec.distinct_elements] do
      let s ← saveState
      try
        let args := #[hv, d.toExpr]
        let args ← if lemma == ``IsVec.distinct_elements then
            pure (args.push (← mkEqRefl (mkConst ``Bool.false)))
          else pure args
        let ne ← mkAppM lemma args
        let want ← mkAppM ``Ne #[r, m.getArg! 1]
        if ← isDefEq (← inferType ne) want then
          return ← mkAppM ``List.not_mem_cons_of_ne_of_not_mem #[ne, ← notMem hv r (m.getArg! 2)]
        s.restore
      catch _ => s.restore
  throwError "vjl_bridge: cannot show {r} ∉ {mods}"

def frameFact (T : Expr) : MetaM Expr := do
  let T := T.consumeMData
  let isV := T.isAppOfArity ``IsVec 7
  let isVV := T.isAppOfArity ``IsVecVec 8
  unless isV || isVV do throwError "vjl_bridge: no fact {T}"
  let h' := T.getArg! 1
  for dF in ← getLCtx do
    if dF.isImplementationDetail then continue
    let tF ← instantiateMVars dF.type
    unless tF.isAppOfArity ``Frame 3 && tF.getArg! 1 == h' do continue
    let h₀ := tF.getArg! 0
    let mods := tF.getArg! 2
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let t ← instantiateMVars d.type
      unless t.getAppFn == T.getAppFn && t.getArg! 1 == h₀ do continue
      let s ← saveState
      try
        let pf ← if isV then do
            let pf ← mkAppM ``IsVec.frame #[d.toExpr, dF.toExpr, ← notMem d.toExpr (t.getArg! 2) mods]
            pure pf
          else do
            unless (← whnfD mods).isAppOfArity ``List.nil 1 do failure
            mkAppM ``IsVecVec.frame_nil #[d.toExpr, dF.toExpr]
        if ← isDefEq (← inferType pf) T then return pf
        s.restore
      catch _ => s.restore
  throwError "vjl_bridge: no fact {T}"

def defEqGuarded (a b : Expr) : MetaM Bool := do
  if ← withReducible (isDefEq a b) then return true
  let s ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxRecDepth := min c.maxRecDepth (c.currRecDepth + 1024) })
      (isDefEq a b))
    fun e => if e.isRuntime then do s.restore; return false else throw e

def atom (T : Expr) : MetaM Expr := do
  let T ← instantiateMVars T
  if T.isAppOfArity ``Eq 3 then
    if ← defEqGuarded (T.getArg! 1) (T.getArg! 2) then return ← mkEqRefl (T.getArg! 1)
  for d in (← getLCtx).decls.toList.reverse.filterMap id do
    if d.isImplementationDetail then continue
    if ← defEqGuarded d.type T then return d.toExpr
  frameFact T <|> ViewBridge.find T

def refinement (goal lem : Expr) (premise : Expr → MetaM Expr) : MetaM Expr := do
  let (args, _, concl) ← forallMetaTelescope (← inferType lem)
  unless concl.isApp && (← isDefEq concl.appFn! goal.appFn!) do failure
  let result := goal.appArg!
  let model := concl.appArg!
  let transport ← if ← isDefEq model result then pure none else do
    let eq ← (atom (← mkEq model result)) <|> (do mkEqSymm (← atom (← mkEq result model)))
    some <$> mkCongrArg goal.appFn! eq
  for arg in args do
    unless ← arg.mvarId!.isAssigned do
      let p ← instantiateMVars (← inferType arg)
      unless ← isProp p do failure
      arg.mvarId!.assign (← premise p)
  let pf := mkAppN lem args
  match transport with
  | some eq => mkEqMP eq pf
  | none => pure pf

partial def prove (T : Expr) (lemmas : Array Expr := #[]) : MetaM Expr := do
  let T ← instantiateMVars T
  if !lemmas.isEmpty && T.isApp && (T.getAppFn.constName? matches some (.str _ "ensures")) then
    for lem in lemmas do
      let s ← saveState
      try return ← refinement T lem (fun p => prove p)
      catch _ => s.restore
  let T' ← stepProp T
  if T'.isAppOfArity ``Exists 2 then
    let α := T'.getArg! 0
    let p := T'.getArg! 1
    let w ← if ← isProp α then prove α lemmas else skeleton α
    let pf ← prove (p.beta #[w]).headBeta lemmas
    return mkApp4 (.const ``Exists.intro T'.getAppFn.constLevels!) α p w pf
  if T'.isAppOfArity ``And 2 then
    let a ← prove (T'.getArg! 0) lemmas
    let b ← prove (T'.getArg! 1) lemmas
    return mkApp4 (mkConst ``And.intro) (T'.getArg! 0) (T'.getArg! 1) a b
  if T'.isConstOf ``True then return mkConst ``True.intro
  if let .forallE n a b bi := T' then
    let s ← saveState
    try return ← atom T' catch _ => s.restore
    if !b.hasLooseBVars && (← isProp a) then
      return ← withLocalDecl n bi a fun h => do
        let a' ← stepProp a
        if a'.isAppOfArity ``Eq 3 && (a'.getArg! 1).isConstOf ``Bool.false && (a'.getArg! 2).isConstOf ``Bool.true then
          return ← mkLambdaFVars #[h] (← mkAppOptM ``False.elim #[b, mkApp (mkConst ``Bool.false_ne_true) h])
        mkLambdaFVars #[h] (← prove b lemmas)
  atom T'

def bridge (g : MVarId) (lemmas : Array Expr := #[]) : MetaM Unit := do
  let (_, g) ← g.intros
  let some g ← prepare g | return
  g.withContext do
    let t ← instantiateMVars (← g.getType)
    let pf ← prove t lemmas
    let pf ← instantiateMVars pf
    if pf.hasExprMVar then throwError "vjl_bridge: the witness is not determined"
    g.assign pf

elab "vjl_bridge" : tactic => do
  bridge (← getMainGoal)
  replaceMainGoal []

end Vjl.Logic.Verify
