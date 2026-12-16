/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Contract
import Lean.Elab.Tactic.ElabTerm

namespace Vjl.Contract

namespace Outcome

def recursiveRun (measure : α → Nat) (body : (α → Option β) → α → Option β) (x : α) : Option β :=
  body (fun y => if _h : measure y < measure x then recursiveRun measure body y else none) x
termination_by measure x

def scanRun (keep : Bool) (f : Int → Option Bool) (lo : Int) : Nat → Option Bool
  | 0 => some keep
  | n + 1 => match f lo with
    | none => none
    | some b => if b = keep then scanRun keep f (lo + 1) n else some (!keep)

theorem result_pure (x : α) : (pure x).result = some x := rfl

theorem result_checked (x : α) (p : Prop) [Decidable p] : (checked x p).result = if p then some x else none := rfl

theorem result_bind (x : Outcome α) (f : α → Outcome β) :
    (x.bind f).result = x.result.bind fun v => (f v).result := by
  by_cases h : x.defined <;> by_cases h' : (f x.value).defined <;> simp [bind, result, checked, h, h']

theorem result_branch (c : Outcome Bool) (yes no : Unit → Outcome α) :
    (branch c yes no).result = c.result.bind fun b => if b then (yes ()).result else (no ()).result := by
  by_cases h : c.defined
  · cases hv : c.value
    · by_cases h' : (no ()).defined <;> simp [branch, result, checked, Holds, h, hv, h']
    · by_cases h' : (yes ()).defined <;> simp [branch, result, checked, Holds, h, hv, h']
  · simp [branch, result, checked, h]

theorem result_truthValue (c : Outcome Bool) : c.truthValue.result = c.result := by
  by_cases h : c.defined <;> cases hv : c.value <;> simp [truthValue, result, checked, Holds, h, hv]

theorem result_of_undefined {x : Outcome α} (h : ¬x.defined) : x.result = none := by
  simp [result, h]

theorem result_mapList (xs : List α) (f : α → Outcome β) :
    (mapList xs f).result = xs.mapM fun x => (f x).result := by
  induction xs with
  | nil => simp [mapList, result, checked]
  | cons x xs ih =>
    rw [List.mapM_cons, ← ih]
    simp only [mapList, result_checked, List.forall_mem_cons, List.map_cons]
    by_cases hx : (f x).defined
    · by_cases hs : ∀ y ∈ xs, (f y).defined
      · rw [ite_eq_left ⟨hx, hs⟩, ite_eq_left hs]
        simp [result, hx]
      · rw [ite_eq_right fun h => hs h.2, ite_eq_right hs]
        simp [result, hx]
    · rw [ite_eq_right fun h => hx h.1]
      simp [result, hx]

theorem result_scan_nil (keep : Bool) (f : Int → Outcome Bool) : (scan keep [] f).result = some keep := by
  simp [scan, result, checked]

theorem result_scan_cons (keep : Bool) (x : Int) (xs : List Int) (f : Int → Outcome Bool)
    (lt : ∀ y ∈ xs, x < y) :
    (scan keep (x :: xs) f).result =
      (f x).result.bind fun b => if b = keep then (scan keep xs f).result else some (!keep) := by
  have least : ∀ z ∈ x :: xs, ¬z < x := by
    intro z hz
    rcases List.mem_cons.mp hz with rfl | hz
    · exact Int.lt_irrefl z
    · have := lt z hz
      lia
  by_cases hd : (f x).defined
  · by_cases hk : (f x).value = keep
    · have hr : (f x).returns keep := ⟨hd, hk⟩
      have hdef : (∀ y ∈ x :: xs, (∀ z ∈ x :: xs, z < y → (f z).returns keep) → (f y).defined) ↔
          (∀ y ∈ xs, (∀ z ∈ xs, z < y → (f z).returns keep) → (f y).defined) := by
        constructor
        · intro h y hy pre
          refine h y (List.mem_cons_of_mem _ hy) fun z hz hzy => ?_
          rcases List.mem_cons.mp hz with rfl | hz
          · exact hr
          · exact pre z hz hzy
        · intro h y hy pre
          rcases List.mem_cons.mp hy with rfl | hy
          · exact hd
          · exact h y hy fun z hz hzy => pre z (List.mem_cons_of_mem _ hz) hzy
      have hval : (∀ y ∈ x :: xs, (f y).returns keep) ↔ (∀ y ∈ xs, (f y).returns keep) := by
        rw [List.forall_mem_cons]
        exact ⟨fun h => h.2, fun h => ⟨hr, h⟩⟩
      have same : scan keep (x :: xs) f = scan keep xs f := eq_of_fields hdef (ite_congr (propext hval) (fun _ => rfl) (fun _ => rfl))
      rw [same]
      simp [result, hd, hk]
    · have hr : ¬(f x).returns keep := fun h => hk h.2
      have hdef : ∀ y ∈ x :: xs, (∀ z ∈ x :: xs, z < y → (f z).returns keep) → (f y).defined := by
        intro y hy pre
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hd
        · exact absurd (pre x List.mem_cons_self (lt y hy)) hr
      have hval : ¬∀ y ∈ x :: xs, (f y).returns keep := fun h => hr (h x List.mem_cons_self)
      have same : scan keep (x :: xs) f = pure (!keep) := eq_of_fields (iff_true_intro hdef) (ite_eq_right hval)
      rw [same, result_pure]
      simp [result, hd, hk]
  · have hdef : ¬∀ y ∈ x :: xs, (∀ z ∈ x :: xs, z < y → (f z).returns keep) → (f y).defined :=
      fun h => hd (h x List.mem_cons_self fun z hz hzx => absurd hzx (least z hz))
    rw [result_of_undefined hdef]
    simp [result, hd]

theorem scanRun_eq (keep : Bool) (f : Int → Outcome Bool) (g : Int → Option Bool)
    (hg : ∀ i, g i = (f i).result) (n : Nat) (lo : Int) :
    scanRun keep g lo n = (scan keep ((List.range n).map fun k : Nat => lo + (k : Int)) f).result := by
  induction n generalizing lo with
  | zero => exact (result_scan_nil keep f).symm
  | succ n ih =>
    have shift : (List.range (n + 1)).map (fun k : Nat => lo + (k : Int)) =
        lo :: (List.range n).map fun k : Nat => (lo + 1) + (k : Int) := by
      rw [List.range_succ_eq_map, List.map_cons, List.map_map]
      congr 1
      · simp
      · apply List.map_congr_left
        intro k _
        simp only [Function.comp_apply]
        lia
    have above : ∀ y ∈ (List.range n).map (fun k : Nat => (lo + 1) + (k : Int)), lo < y := by
      simp only [List.mem_map, List.mem_range]
      rintro _ ⟨k, _, rfl⟩
      lia
    rw [shift, result_scan_cons keep lo _ f above, scanRun, hg, ← ih]
    cases (f lo).result <;> rfl

theorem recursiveRun_eq [Inhabited β] (measure : α → Nat) (run : (α → Option β) → α → Option β)
    (body : (α → Outcome β) → α → Outcome β)
    (step : ∀ (r : α → Option β) (g : α → Outcome β), (∀ y, r y = (g y).result) → ∀ x, run r x = (body g x).result)
    (x : α) : recursiveRun measure run x = (recursive measure body x).result := by
  rw [recursiveRun, recursive]
  apply step
  intro y
  by_cases hlt : measure y < measure x
  · rw [dite_eq_left hlt, dite_eq_left hlt]
    exact recursiveRun_eq measure run body step y
  · rw [dite_eq_right hlt, dite_eq_right hlt]
    rfl
termination_by measure x

end Outcome

def Expr.run : Expr Id α → Option α
  | .var v => some v
  | .integer x => some x
  | .boolean b => some b
  | .float bits => some (Binary64.ofBits bits)
  | .floatOfInt a => a.run.bind fun x => some (Binary64.ofInt x)
  | .floatUnary op a => a.run.bind fun x => (op.apply x).result
  | .floatBinary op a b => a.run.bind fun x => b.run.bind fun y => some (op.apply x y)
  | .string s => some s
  | .unit => some ()
  | .intOp op a b => a.run.bind fun x => b.run.bind fun y => (op.apply x y).result
  | .neg a => a.run.bind fun x => some (-x)
  | .abs a => a.run.bind fun x => some (if x < 0 then -x else x)
  | .convert t a => a.run.bind fun x => if t.InRange x then some x else none
  | .bitBinary t op a b => a.run.bind fun x => b.run.bind fun y => (bitResult t op x y).result
  | .complement t a => a.run.bind fun x => some (t.wrap (BitFn.apply t .not x))
  | .boolOp op a b => a.run.bind fun x => b.run.bind fun y => some (op.apply x y)
  | .relation op a b => a.run.bind fun x => b.run.bind fun y => some (op.apply x y)
  | @Expr.eq _ _ _ a b => a.run.bind fun x => b.run.bind fun y => some (decide (x = y))
  | .not a => a.run.bind fun x => some (!x)
  | .truthValue a => a.run
  | .andThen a b => a.run.bind fun x => if x then b.run else some false
  | .orElse a b => a.run.bind fun x => if x then some true else b.run
  | .cond c a b => c.run.bind fun x => if x then a.run else b.run
  | @Expr.undefined _ _ _ => none
  | .letE x body => x.run.bind fun v => (body v).run
  | .pair a b => a.run.bind fun x => b.run.bind fun y => some (x, y)
  | .fst a => a.run.bind fun x => some x.1
  | .snd a => a.run.bind fun x => some x.2
  | .nil => some []
  | .cons x xs => x.run.bind fun v => xs.run.bind fun vs => some (v :: vs)
  | .append xs ys => xs.run.bind fun a => ys.run.bind fun b => some (a ++ b)
  | .range a b => a.run.bind fun lo => b.run.bind fun hi => some (irange lo hi)
  | .size xs => xs.run.bind fun vs => some (vs.length : Int)
  | .matrixSize a d => a.run.bind fun v => d.run.bind fun k =>
      if 1 ≤ k then some (v.dimension k) else none
  | @Expr.matrixGet _ _ _ a i j => a.run.bind fun v => i.run.bind fun row => j.run.bind fun col =>
      if (1 ≤ row ∧ row ≤ v.rows) ∧ (1 ≤ col ∧ col ≤ v.cols) then some (v.get row col) else none
  | .matrixLength a => a.run.bind fun v => some (v.rows * v.cols)
  | .strLength s => s.run.bind fun v => some (strChars 0 v : Int)
  | @Expr.get _ _ _ xs i => xs.run.bind fun vs => i.run.bind fun k =>
      if 1 ≤ k ∧ k ≤ vs.length then some vs⟦k⟧ else none
  | .slice xs a b => xs.run.bind fun vs => a.run.bind fun lo => b.run.bind fun hi =>
      if hi < lo ∨ (1 ≤ lo ∧ hi ≤ vs.length) then some (Vjl.slice vs lo hi) else none
  | @Expr.member _ _ _ x xs => x.run.bind fun a => xs.run.bind fun vs => some (decide (a ∈ vs))
  | .map xs f => xs.run.bind fun vs => vs.mapM fun v => (f v).run
  | .scan keep _ a b f => a.run.bind fun lo => b.run.bind fun hi =>
      Outcome.scanRun keep (fun i => (f i).run) lo (hi - lo + 1).toNat
  | .sum xs => xs.run.bind fun vs => some vs.sum
  | .call _ _ r args => args.run.bind r

inductive Expr.Agree : {α : Type} → Expr Id α → Expr Id α → Prop where
  | var (v : α) : Agree (.var v) (.var v)
  | integer (x : Int) : Agree (.integer x) (.integer x)
  | boolean (b : Bool) : Agree (.boolean b) (.boolean b)
  | float (bits : UInt64) : Agree (.float bits) (.float bits)
  | floatOfInt {a a' : Expr Id Int} : Agree a a' → Agree (.floatOfInt a) (.floatOfInt a')
  | floatUnary (op : FloatUnary α) {a a' : Expr Id Binary64} : Agree a a' →
      Agree (.floatUnary op a) (.floatUnary op a')
  | floatBinary (op : FloatBinary α) {a a' b b' : Expr Id Binary64} : Agree a a' → Agree b b' →
      Agree (.floatBinary op a b) (.floatBinary op a' b')
  | string (s : Str) : Agree (.string s) (.string s)
  | unit : Agree .unit .unit
  | intOp (op : IntOp) {a a' b b' : Expr Id Int} : Agree a a' → Agree b b' → Agree (.intOp op a b) (.intOp op a' b')
  | neg {a a' : Expr Id Int} : Agree a a' → Agree (.neg a) (.neg a')
  | abs {a a' : Expr Id Int} : Agree a a' → Agree (.abs a) (.abs a')
  | convert (t : IntTy) {a a' : Expr Id Int} : Agree a a' → Agree (.convert t a) (.convert t a')
  | bitBinary (t : IntTy) (op : BitOp) {a a' b b' : Expr Id Int} : Agree a a' → Agree b b' →
      Agree (.bitBinary t op a b) (.bitBinary t op a' b')
  | complement (t : IntTy) {a a' : Expr Id Int} : Agree a a' → Agree (.complement t a) (.complement t a')
  | boolOp (op : BoolOp) {a a' b b' : Expr Id Bool} : Agree a a' → Agree b b' → Agree (.boolOp op a b) (.boolOp op a' b')
  | relation (op : Relation) {a a' b b' : Expr Id Int} : Agree a a' → Agree b b' →
      Agree (.relation op a b) (.relation op a' b')
  | eq {inst : DecidableEq α} {a a' b b' : Expr Id α} : Agree a a' → Agree b b' →
      Agree (@Expr.eq _ _ inst a b) (@Expr.eq _ _ inst a' b')
  | not {a a' : Expr Id Bool} : Agree a a' → Agree (.not a) (.not a')
  | truthValue {a a' : Expr Id Bool} : Agree a a' → Agree (.truthValue a) (.truthValue a')
  | andThen {a a' b b' : Expr Id Bool} : Agree a a' → Agree b b' → Agree (.andThen a b) (.andThen a' b')
  | orElse {a a' b b' : Expr Id Bool} : Agree a a' → Agree b b' → Agree (.orElse a b) (.orElse a' b')
  | cond {c c' : Expr Id Bool} {a a' b b' : Expr Id α} : Agree c c' → Agree a a' → Agree b b' →
      Agree (.cond c a b) (.cond c' a' b')
  | undefined {inst : Inhabited α} : Agree (@Expr.undefined _ _ inst) (@Expr.undefined _ _ inst)
  | letE {x x' : Expr Id α} {body body' : α → Expr Id β} : Agree x x' → (∀ v, Agree (body v) (body' v)) →
      Agree (.letE x body) (.letE x' body')
  | pair {a a' : Expr Id α} {b b' : Expr Id β} : Agree a a' → Agree b b' → Agree (.pair a b) (.pair a' b')
  | fst {a a' : Expr Id (α × β)} : Agree a a' → Agree (.fst a) (.fst a')
  | snd {a a' : Expr Id (α × β)} : Agree a a' → Agree (.snd a) (.snd a')
  | nil {β : Type} : Agree (@Expr.nil Id β) (@Expr.nil Id β)
  | cons {x x' : Expr Id α} {xs xs' : Expr Id (List α)} : Agree x x' → Agree xs xs' →
      Agree (.cons x xs) (.cons x' xs')
  | append {xs xs' ys ys' : Expr Id (List α)} : Agree xs xs' → Agree ys ys' →
      Agree (.append xs ys) (.append xs' ys')
  | range {a a' b b' : Expr Id Int} : Agree a a' → Agree b b' → Agree (.range a b) (.range a' b')
  | size {xs xs' : Expr Id (List α)} : Agree xs xs' → Agree (.size xs) (.size xs')
  | matrixSize {a a' : Expr Id (MatrixValue α)} {d d' : Expr Id Int} : Agree a a' → Agree d d' →
      Agree (.matrixSize a d) (.matrixSize a' d')
  | matrixGet {inst : Inhabited α} {a a' : Expr Id (MatrixValue α)} {i i' j j' : Expr Id Int} :
      Agree a a' → Agree i i' → Agree j j' → Agree (@Expr.matrixGet _ _ inst a i j) (@Expr.matrixGet _ _ inst a' i' j')
  | matrixLength {a a' : Expr Id (MatrixValue α)} : Agree a a' → Agree (.matrixLength a) (.matrixLength a')
  | strLength {s s' : Expr Id Str} : Agree s s' → Agree (.strLength s) (.strLength s')
  | get {inst : Inhabited α} {xs xs' : Expr Id (List α)} {i i' : Expr Id Int} : Agree xs xs' → Agree i i' →
      Agree (@Expr.get _ _ inst xs i) (@Expr.get _ _ inst xs' i')
  | slice {xs xs' : Expr Id (List α)} {a a' b b' : Expr Id Int} : Agree xs xs' → Agree a a' → Agree b b' →
      Agree (.slice xs a b) (.slice xs' a' b')
  | member {inst : DecidableEq α} {x x' : Expr Id α} {xs xs' : Expr Id (List α)} : Agree x x' → Agree xs xs' →
      Agree (@Expr.member _ _ inst x xs) (@Expr.member _ _ inst x' xs')
  | map {xs xs' : Expr Id (List α)} {f f' : α → Expr Id β} : Agree xs xs' → (∀ v, Agree (f v) (f' v)) →
      Agree (.map xs f) (.map xs' f')
  | scan (keep total : Bool) {a a' b b' : Expr Id Int} {f f' : Int → Expr Id Bool} : Agree a a' → Agree b b' →
      (∀ i, Agree (f i) (f' i)) → Agree (.scan keep total a b f) (.scan keep total a' b' f')
  | sum {xs xs' : Expr Id (List Int)} : Agree xs xs' → Agree (.sum xs) (.sum xs')
  | call (id : String) {f f' : α → Outcome β} {r r' : α → Option β} {args args' : Expr Id α} :
      (∀ a, r a = (f' a).result) → Agree args args' → Agree (.call id f r args) (.call id f' r' args')

abbrev Expr.Runs (e : Expr Id α) : Prop := Expr.Agree e e

open Outcome in
theorem Expr.Agree.run_eq {e e' : Expr Id α} (h : Expr.Agree e e') : e.run = e'.denote.result := by
  induction h with
  | map _ _ ihx ihf =>
    simp only [Expr.run, Expr.denote, result_bind, ihx, ihf, result_mapList]
    rfl
  | scan keep total _ _ _ iha ihb ihf =>
    simp only [Expr.run, Expr.denote, result_bind, iha, ihb]
    congr 1
    funext lo
    congr 1
    funext hi
    rw [scanRun_eq keep _ _ ihf]
    cases total <;> rfl
  | call _ hr _ ih =>
    simp only [Expr.run, Expr.denote, result_bind, ih]
    rw [show _ = _ from funext hr]
  | truthValue _ ih => simp only [Expr.run, Expr.denote, result_truthValue, ih]
  | andThen _ _ iha ihb => simp only [Expr.run, Expr.denote, result_branch, result_pure, iha, ihb]
  | orElse _ _ iha ihb => simp only [Expr.run, Expr.denote, result_branch, result_pure, iha, ihb]
  | cond _ _ _ ihc iha ihb => simp only [Expr.run, Expr.denote, result_branch, ihc, iha, ihb]
  | undefined => rfl
  | _ => simp only [Expr.run, Expr.denote, result_bind, result_pure, result_checked, *]

theorem Expr.Runs.run_eq {e : Expr Id α} (h : e.Runs) : e.run = e.denote.result := Expr.Agree.run_eq h

namespace Run

open Lean Meta Elab Tactic

def equationHead (t : Lean.Expr) : MetaM (Option Lean.Expr) :=
  forallTelescopeReducing t fun _ b => return if b.isAppOfArity ``Eq 3 then some (b.getArg! 1).getAppFn else none

def tryClose (g : MVarId) (h : Lean.Expr) : MetaM Bool := do
  let s ← saveState
  try
    if (← g.apply h).isEmpty then return true
  catch _ => pure ()
  s.restore
  return false

def closeCall (lemmas : Array Lean.Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some (_, lhs, rhs) := ty.eq? | throwError "vjl_runs: expected an equation, found{indentExpr ty}"
  let lhs := lhs.headBeta
  let rhs := if rhs.isAppOfArity ``Vjl.Contract.Outcome.result 2 then
      mkApp2 rhs.appFn!.appFn! (rhs.getArg! 0) (rhs.getArg! 1).headBeta else rhs
  let g ← g.replaceTargetDefEq (← mkEq lhs rhs)
  let head := lhs.getAppFn
  let mut candidates := #[]
  for h in ← getLCtx do
    unless h.isImplementationDetail do candidates := candidates.push h.toExpr
  candidates := candidates ++ lemmas
  if let some c := head.constName? then
    let conventional := c.appendAfter "_eq"
    if (← getEnv).contains conventional then candidates := candidates.push (← mkConstWithFreshMVarLevels conventional)
  for h in candidates do
    if (← equationHead (← instantiateMVars (← inferType h))) == some head then
      if ← tryClose g h then return
  unless ← isDefEq lhs rhs do
    throwError "vjl_runs: cannot show that the runner agrees with the method:{indentExpr (← mkEq lhs rhs)}"
  g.assign (← mkEqRefl lhs)

partial def runsGoal (lemmas : Array Lean.Expr) (g : MVarId) : MetaM Unit := g.withContext do
  let ty ← whnfR (← instantiateMVars (← g.getType))
  if ty.isAppOfArity ``And 2 then
    let lhs ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 0)
    let rhs ← mkFreshExprSyntheticOpaqueMVar (ty.getArg! 1)
    g.assign (mkApp4 (mkConst ``And.intro) (ty.getArg! 0) (ty.getArg! 1) lhs rhs)
    runsGoal lemmas lhs.mvarId!
    runsGoal lemmas rhs.mvarId!
    return
  if ty.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return
  if ty.isForall then
    let (_, g) ← g.intro1
    runsGoal lemmas g
    return
  if ty.isAppOfArity ``Vjl.Contract.Expr.Agree 3 then
    let e ← whnf (ty.getArg! 1)
    let some c := e.getAppFn.constName? | throwError "vjl_runs: not a contract expression:{indentExpr e}"
    unless c.getPrefix == ``Vjl.Contract.Expr do throwError "vjl_runs: not a contract expression:{indentExpr e}"
    let ctor := Name.str ``Vjl.Contract.Expr.Agree c.getString!
    for g' in ← g.apply (← mkConstWithFreshMVarLevels ctor) do
      unless ← g'.isAssigned do runsGoal lemmas g'
    return
  if ty.isAppOfArity ``Eq 3 then
    closeCall lemmas g
    return
  throwError "vjl_runs: unexpected goal{indentExpr ty}"

syntax (name := vjlRuns) "vjl_runs" (" [" term,* "]")? : tactic

@[tactic vjlRuns] def evalVjlRuns : Tactic := fun stx => withMainContext do
  let lemmas ← match stx[1].getOptional? with
    | some group => group[1].getSepArgs.mapM fun t => elabTerm t none
    | none => pure #[]
  let g ← getMainGoal
  runsGoal lemmas g
  replaceMainGoal []

end Run

end Vjl.Contract
