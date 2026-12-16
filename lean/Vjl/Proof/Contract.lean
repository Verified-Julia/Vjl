/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Lemmas
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Generalize

namespace Vjl.Contract.Outcome

theorem irange_ordered (a b : Int) : (irange a b).Pairwise (· < ·) := by
  apply List.pairwise_map.mpr
  exact List.pairwise_lt_range.imp fun {i j} h => by change a + (i : Int) < a + (j : Int); lia

@[congr] theorem scan_congr (keep : Bool) {xs ys : List Int} {f g : Int → Outcome Bool}
    (same : xs = ys) (atIndex : ∀ i ∈ ys, f i = g i) : scan keep xs f = scan keep ys g := by
  subst ys
  have returns (b : Bool) (i : Int) (hi : i ∈ xs) : (f i).returns b ↔ (g i).returns b := by
    rw [atIndex i hi]
  have all : (∀ i ∈ xs, (f i).returns keep) ↔ (∀ i ∈ xs, (g i).returns keep) :=
    forall_congr' fun i => forall_congr' fun hi => returns keep i hi
  apply eq_of_fields
  · change (∀ i ∈ xs, (∀ j ∈ xs, j < i → (f j).returns keep) → (f i).defined) ↔
      ∀ i ∈ xs, (∀ j ∈ xs, j < i → (g j).returns keep) → (g i).defined
    refine forall_congr' fun i => forall_congr' fun hi => imp_congr ?_ (by rw [atIndex i hi])
    exact forall_congr' fun j => forall_congr' fun hj => forall_congr' fun _ => returns keep j hj
  · simp only [scan, checked, propext all]

@[simp] theorem checked_index [Inhabited α] (xs : List α) (i : Int) (hi : i ∈ irange 1 xs.length) :
    checked xs⟦i⟧ (1 ≤ i ∧ i ≤ xs.length) = pure xs⟦i⟧ := by
  apply eq_of_fields
  · exact iff_true_intro (mem_irange.mp hi)
  · rfl

@[congr] theorem mapList_congr {xs ys : List α} {f g : α → Outcome β}
    (same : xs = ys) (atIndex : ∀ x ∈ ys, f x = g x) : mapList xs f = mapList ys g := by
  subst ys
  apply eq_of_fields
  · exact forall_congr' fun x => forall_congr' fun hx => by rw [atIndex x hx]
  · exact List.map_congr_left fun x hx => congrArg Outcome.value (atIndex x hx)

@[simp] theorem mapList_defined (xs : List α) (f : α → Outcome β) :
    (mapList xs f).defined ↔ ∀ x ∈ xs, (f x).defined := Iff.rfl

@[simp] theorem mapList_value (xs : List α) (f : α → Outcome β) :
    (mapList xs f).value = xs.map fun x => (f x).value := rfl

private theorem first_stop (xs : List Int) (ordered : xs.Pairwise (· < ·))
    (p q : Int → Prop)
    (test : ∀ x ∈ xs, (∀ y ∈ xs, y < x → p y) → p x ∨ q x) :
    (∀ x ∈ xs, p x) ∨ ∃ x ∈ xs, q x ∧ ∀ y ∈ xs, y < x → p y := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨head, tail⟩ := List.pairwise_cons.mp ordered
    have least : ∀ y ∈ x :: xs, y < x → p y := by
      intro y hy hlt
      rcases List.mem_cons.mp hy with rfl | hy
      · exact False.elim (Int.lt_irrefl _ hlt)
      · exact False.elim (Int.lt_asymm hlt (head _ hy))
    obtain hx | hx := test _ List.mem_cons_self least
    · have sub : ∀ z ∈ xs, (∀ y ∈ xs, y < z → p y) → p z ∨ q z := by
        intro z hz h
        apply test z (List.mem_cons_of_mem _ hz)
        intro y hy hlt
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact h y hy hlt
      obtain all | ⟨z, hz, stop, before⟩ := ih tail sub
      · exact Or.inl (by simpa using And.intro hx all)
      · refine Or.inr ⟨z, List.mem_cons_of_mem _ hz, stop, ?_⟩
        intro y hy hlt
        rcases List.mem_cons.mp hy with rfl | hy
        · exact hx
        · exact before y hy hlt
    · exact Or.inr ⟨x, List.mem_cons_self, hx, least⟩

private theorem returns_other {r : Outcome Bool} {b : Bool} (hr : r.defined) :
    r.returns b ∨ r.returns (!b) := by
  cases b <;> cases hv : r.value <;> simp [returns, hr, hv]

private theorem disjoint_returns {r : Outcome Bool} {b : Bool} (h : r.returns b)
    (h' : r.returns (!b)) : False := by
  have hb := h.2.symm.trans h'.2
  cases b <;> contradiction

theorem scan_keep (xs : List Int) (f : Int → Outcome Bool) (b : Bool) :
    (scan b xs f).returns b ↔ ∀ x ∈ xs, (f x).returns b := by
  constructor
  · intro h
    by_cases all : ∀ x ∈ xs, (f x).returns b
    · exact all
    · have stopped := h.2
      simp only [scan, checked, ite_eq_right all] at stopped
      cases b <;> contradiction
  · intro all
    exact ⟨fun x hx _ => (all x hx).1, by simp only [scan, checked, ite_eq_left all]⟩

theorem scan_stop (xs : List Int) (ordered : xs.Pairwise (· < ·))
    (f : Int → Outcome Bool) (b : Bool) :
    (scan b xs f).returns (!b) ↔ ∃ x ∈ xs, (f x).returns (!b) ∧ ∀ y ∈ xs, y < x → (f y).returns b := by
  constructor
  · intro h
    obtain all | first := first_stop xs ordered (fun x => (f x).returns b)
      (fun x => (f x).returns (!b)) (fun x hx hp => returns_other (h.1 x hx hp))
    · exact False.elim (disjoint_returns ((scan_keep xs f b).mpr all) h)
    · exact first
  · rintro ⟨x, hx, hstop, hpre⟩
    have not_all : ¬∀ y ∈ xs, (f y).returns b := fun h => disjoint_returns (h x hx) hstop
    refine ⟨?_, ?_⟩
    · intro z hz hbefore
      rcases Int.lt_trichotomy z x with hlt | rfl | hgt
      · exact (hpre z hz hlt).1
      · exact hstop.1
      · exact (disjoint_returns (hbefore x hx hgt) hstop).elim
    · simp [scan, checked, not_all]

@[simp] theorem scan_all_true (lo hi : Int) (f : Int → Outcome Bool) :
    (scan true (irange lo hi) f).Holds ↔ ∀ x ∈ irange lo hi, (f x).Holds :=
  scan_keep _ _ _

@[simp] theorem scan_any_false (lo hi : Int) (f : Int → Outcome Bool) :
    (scan false (irange lo hi) f).Refutes ↔ ∀ x ∈ irange lo hi, (f x).Refutes :=
  scan_keep _ _ _

@[simp] theorem scan_any_true (lo hi : Int) (f : Int → Outcome Bool) :
    (scan false (irange lo hi) f).Holds ↔ ∃ x ∈ irange lo hi, (f x).Holds ∧
      ∀ y ∈ irange lo hi, y < x → (f y).Refutes :=
  scan_stop _ (irange_ordered _ _) _ false

@[simp] theorem scan_all_false (lo hi : Int) (f : Int → Outcome Bool) :
    (scan true (irange lo hi) f).Refutes ↔ ∃ x ∈ irange lo hi, (f x).Refutes ∧
      ∀ y ∈ irange lo hi, y < x → (f y).Holds :=
  scan_stop _ (irange_ordered _ _) _ true

theorem exists_stop {xs : List Int} {f : Int → Outcome Bool} {keep : Bool}
    (ordered : xs.Pairwise (· < ·)) (total : ∀ x ∈ xs, (f x).defined) :
    (∃ x ∈ xs, (f x).returns (!keep) ∧ ∀ y ∈ xs, y < x → (f y).returns keep) ↔
      ∃ x ∈ xs, (f x).returns (!keep) := by
  constructor
  · rintro ⟨x, hx, stop, _⟩
    exact ⟨x, hx, stop⟩
  · rintro ⟨x, hx, stop⟩
    obtain all | first := first_stop xs ordered (fun x => (f x).returns keep)
      (fun x => (f x).returns (!keep)) (fun k hk _ => returns_other (total k hk))
    · exact (disjoint_returns (all x hx) stop).elim
    · exact first

@[simp] theorem totalScan_ite (keep : Bool) (xs : List Int) (p : Prop) [Decidable p]
    (yes no : Int → Outcome Bool) :
    totalScan keep xs (fun x => if p then yes x else no x) =
      if p then totalScan keep xs yes else totalScan keep xs no := by
  by_cases h : p <;> simp [h]

@[simp high] theorem scan_any_total (lo hi : Int) (f : Int → Outcome Bool)
    (h : ∀ x ∈ irange lo hi, (f x).defined) :
    (totalScan false (irange lo hi) f).Holds ↔ ∃ x ∈ irange lo hi, (f x).Holds :=
  (scan_any_true lo hi f).trans (exists_stop (keep := false) (irange_ordered _ _) h)

@[simp high] theorem scan_all_total (lo hi : Int) (f : Int → Outcome Bool)
    (h : ∀ x ∈ irange lo hi, (f x).defined) :
    (totalScan true (irange lo hi) f).Refutes ↔ ∃ x ∈ irange lo hi, (f x).Refutes :=
  (scan_all_false lo hi f).trans (exists_stop (keep := true) (irange_ordered _ _) h)

@[simp] theorem total_all_holds (lo hi : Int) (f : Int → Outcome Bool) :
    (totalScan true (irange lo hi) f).Holds ↔ ∀ x ∈ irange lo hi, (f x).Holds := scan_all_true ..

@[simp] theorem total_any_refutes (lo hi : Int) (f : Int → Outcome Bool) :
    (totalScan false (irange lo hi) f).Refutes ↔ ∀ x ∈ irange lo hi, (f x).Refutes := scan_any_false ..

@[simp] theorem total_scan_defined (b : Bool) (xs : List Int) (f : Int → Outcome Bool)
    (h : ∀ x ∈ xs, (f x).defined) : (totalScan b xs f).defined := fun x hx _ => h x hx

@[simp low] theorem total_scan_domain (b : Bool) (xs : List Int) (f : Int → Outcome Bool) :
    (totalScan b xs f).defined ↔ ∀ x ∈ xs, (∀ y ∈ xs, y < x → (f y).returns b) → (f x).defined :=
  Iff.rfl

@[simp] theorem bind_holds (x : Outcome α) (f : α → Outcome Bool) :
    (x.bind f).Holds ↔ x.defined ∧ (f x.value).Holds := by simp [bind, checked, Holds, and_assoc]

@[simp] theorem bind_refutes (x : Outcome α) (f : α → Outcome Bool) :
    (x.bind f).Refutes ↔ x.defined ∧ (f x.value).Refutes := by simp [bind, checked, Refutes, and_assoc]

@[simp] theorem bind_defined (x : Outcome α) (f : α → Outcome β) :
    (x.bind f).defined ↔ x.defined ∧ (f x.value).defined := Iff.rfl

@[simp] theorem bind_value (x : Outcome α) (f : α → Outcome β) :
    (x.bind f).value = (f x.value).value := rfl

@[simp] theorem pure_defined (x : α) : (pure x).defined := trivial
@[simp] theorem pure_value (x : α) : (pure x).value = x := rfl
@[simp] theorem checked_defined (x : α) (p : Prop) [Decidable p] : (checked x p).defined ↔ p := Iff.rfl
@[simp] theorem checked_value (x : α) (p : Prop) [Decidable p] : (checked x p).value = x := rfl
@[simp] theorem pure_holds (x : Bool) : (pure x).Holds ↔ x = true := by simp [Holds]
@[simp] theorem pure_refutes (x : Bool) : (pure x).Refutes ↔ x = false := by simp [Refutes]
@[simp] theorem checked_holds (x : Bool) (p : Prop) [Decidable p] : (checked x p).Holds ↔ p ∧ x = true := Iff.rfl
@[simp] theorem checked_refutes (x : Bool) (p : Prop) [Decidable p] : (checked x p).Refutes ↔ p ∧ x = false := Iff.rfl

@[simp] theorem scan_defined (b : Bool) (xs : List Int) (f : Int → Outcome Bool) :
    (scan b xs f).defined ↔ ∀ x ∈ xs, (∀ y ∈ xs, y < x → (f y).returns b) → (f x).defined := Iff.rfl

@[simp] theorem returns_true (r : Outcome Bool) : r.returns true ↔ r.Holds := Iff.rfl
@[simp] theorem returns_false (r : Outcome Bool) : r.returns false ↔ r.Refutes := Iff.rfl

theorem refutes_total (r : Outcome Bool) (total : r.defined) : r.Refutes ↔ ¬ r.Holds := by
  cases h : r.value <;> simp [Holds, Refutes, total, h]

@[simp] theorem ite_defined (p : Prop) [Decidable p] (x y : Outcome α) :
    (if p then x else y).defined ↔ ((p → x.defined) ∧ (¬p → y.defined)) := by
  by_cases h : p <;> simp [h]

@[simp] theorem ite_value (p : Prop) [Decidable p] (x y : Outcome α) :
    (if p then x else y).value = if p then x.value else y.value := by
  by_cases h : p <;> simp [h]

@[simp] theorem ite_holds (p : Prop) [Decidable p] (x y : Outcome Bool) :
    (if p then x else y).Holds ↔ ((p → x.Holds) ∧ (¬p → y.Holds)) := by
  by_cases h : p <;> simp [h]

@[simp] theorem ite_refutes (p : Prop) [Decidable p] (x y : Outcome Bool) :
    (if p then x else y).Refutes ↔ ((p → x.Refutes) ∧ (¬p → y.Refutes)) := by
  by_cases h : p <;> simp [h]

@[simp] theorem branch_holds (c : Outcome Bool) (x y : Unit → Outcome Bool) :
    (branch c x y).Holds ↔ c.Holds ∧ (x ()).Holds ∨ c.Refutes ∧ (y ()).Holds := by
  cases h : c.value <;> by_cases hd : c.defined <;> simp [branch, checked, Holds, Refutes, h, hd]

@[simp] theorem branch_refutes (c : Outcome Bool) (x y : Unit → Outcome Bool) :
    (branch c x y).Refutes ↔ c.Holds ∧ (x ()).Refutes ∨ c.Refutes ∧ (y ()).Refutes := by
  cases h : c.value <;> by_cases hd : c.defined <;> simp [branch, checked, Holds, Refutes, h, hd]

@[simp] theorem branch_defined (c : Outcome Bool) (x y : Unit → Outcome α) :
    (branch c x y).defined ↔ c.defined ∧ (c.Holds → (x ()).defined) ∧ (c.Refutes → (y ()).defined) := by
  cases h : c.value <;> by_cases hc : c.defined <;> simp [branch, Holds, Refutes, h, hc]

@[simp high] theorem seq_and_defined (a b : Outcome Bool) :
    (branch a (fun _ => b) (fun _ => pure false)).defined ↔ a.defined ∧ (a.Holds → b.defined) := by simp

@[simp high] theorem seq_or_defined (a b : Outcome Bool) :
    (branch a (fun _ => pure true) (fun _ => b)).defined ↔ a.defined ∧ (a.Refutes → b.defined) := by simp

@[simp] theorem branch_value (c : Outcome Bool) (x y : Unit → Outcome α) :
    (branch c x y).value = if c.Holds then (x ()).value else (y ()).value := by
  by_cases h : c.Holds <;> simp [branch, h]

@[simp high] theorem seq_and_false (a b : Outcome Bool) :
    (branch a (fun _ => b) (fun _ => pure false)).Refutes ↔ a.Refutes ∨ (a.Holds ∧ b.Refutes) := by
  simp [or_comm]

@[simp high] theorem seq_or_true (a b : Outcome Bool) :
    (branch a (fun _ => pure true) (fun _ => b)).Holds ↔ a.Holds ∨ (a.Refutes ∧ b.Holds) := by simp

@[simp high] theorem smaller_measure (a b : Int) :
    a.toNat < b.toNat ↔ 0 < b ∧ a < b := by lia

@[simp] theorem smaller_sub_one (a : Int) : a - 1 < a := by lia
@[simp] theorem smaller_add_one (a : Int) : a < a + 1 := by lia

@[simp] theorem shorter_length (xs : List α) : xs.length - 1 < xs.length ↔ xs ≠ [] := by
  cases xs <;> simp

theorem bool_eq_of_true {x y : Bool} (h : x = true ↔ y = true) : x = y := by
  cases x <;> cases y <;> simp_all

theorem eq_decision (b : Bool) (p : Prop) [Decidable p] : b = decide p ↔ (b = true ↔ p) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]

theorem decision_eq (p : Prop) [Decidable p] (b : Bool) : decide p = b ↔ (p ↔ b = true) := by
  rw [Bool.eq_iff_iff, decide_eq_true_eq]

theorem or_negative (p q : Prop) : (p ∨ ¬p ∧ q) ↔ p ∨ q := by
  by_cases h : p <;> simp [h]

theorem or_positive (p q : Prop) : (¬p ∨ p ∧ q) ↔ ¬p ∨ q := by
  by_cases h : p <;> simp [h]

theorem or_opposite_le (a b : Int) (p : Prop) : (a ≤ b ∨ b < a ∧ p) ↔ a ≤ b ∨ p := by
  by_cases h : a ≤ b
  · simp [h]
  · simp [h, Int.lt_of_not_ge h]

theorem or_opposite_lt (a b : Int) (p : Prop) : (a < b ∨ b ≤ a ∧ p) ↔ a < b ∨ p := by
  by_cases h : a < b <;> simp [h, show b ≤ a ↔ ¬a < b by lia]

theorem bool_cases (c : Bool) (p q : Prop) :
    (c = true ∧ p ∨ c = false ∧ q) ↔ ((c = true → p) ∧ (c = false → q)) := by
  cases c <;> simp

@[simp] theorem truth_defined (c : Outcome Bool) : c.truthValue.defined ↔ c.defined := Iff.rfl
@[simp] theorem truth_value (c : Outcome Bool) : c.truthValue.value = decide c.Holds := rfl
@[simp] theorem truth_holds (c : Outcome Bool) : c.truthValue.Holds ↔ c.Holds := by
  by_cases d : c.defined <;> simp [truthValue, Holds, d]
@[simp] theorem truth_refutes (c : Outcome Bool) : c.truthValue.Refutes ↔ c.Refutes := by
  cases h : c.value <;> by_cases d : c.defined <;> simp [truthValue, Holds, Refutes, h, d]

@[simp high] theorem not_holds (c : Outcome Bool) :
    (c.bind fun b => pure (!b)).Holds ↔ c.Refutes := by
  cases h : c.value <;> simp [Refutes, h]

@[simp high] theorem not_refutes (c : Outcome Bool) :
    (c.bind fun b => pure (!b)).Refutes ↔ c.Holds := by
  cases h : c.value <;> simp [Holds, h]

@[simp] theorem bind_pure (x : α) (f : α → Outcome β) : (pure x).bind f = f x := by
  cases h : f x with
  | mk v p => simp [bind, pure, checked, h]

theorem recursive_solution_on [Inhabited β] (P : α → Prop) [DecidablePred P] (measure : α → Nat)
    (body : (α → Outcome β) → α → Outcome β) (solution : α → Outcome β)
    (step : ∀ x, P x → body (fun y => if measure y < measure x then
      (if P y then solution y else recursive measure body y) else checked default False) x = solution x)
    (x : α) (hx : P x) : recursive measure body x = solution x := by
  have key : ∀ n x, measure x = n → P x → recursive measure body x = solution x := by
    intro n
    induction n using Nat.strongRecOn with
    | _ n ih =>
      intro x hm hx
      rw [recursive]
      have calls : (fun y => if _h : measure y < measure x then recursive measure body y else checked default False) =
          (fun y => if measure y < measure x then (if P y then solution y else recursive measure body y)
            else checked default False) := by
        funext y
        by_cases hlt : measure y < measure x
        · rw [dite_eq_left hlt, ite_eq_left hlt]
          by_cases hy : P y
          · rw [ite_eq_left hy]
            exact ih (measure y) (hm ▸ hlt) y rfl hy
          · rw [ite_eq_right hy]
        · rw [dite_eq_right hlt, ite_eq_right hlt]
      rw [calls]
      exact step x hx
  exact key _ x rfl hx

end Vjl.Contract.Outcome

theorem Vjl.Binary64.neg_mk (bits : UInt64) :
    Binary64.neg ⟨bits⟩ = ⟨(bits.toNat ^^^ Binary64.signMask).toUInt64⟩ := by
  change Binary64.mk (bits ^^^ _) = Binary64.mk (UInt64.ofNat _)
  rw [UInt64.ofNat_xor, UInt64.ofNat_toNat]
  rfl

open Vjl.Contract in
macro "vjl_contract_reduce" h:ident : tactic => `(tactic|
  simp +contextual [Expr.denote, IntOp.apply, Relation.apply, BoolOp.apply, bitResult,
    Vjl.Binary64.zero, Vjl.Binary64.infinity, Vjl.Binary64.nan, Vjl.Binary64.pack,
    Vjl.Binary64.signMask, Vjl.Binary64.fractionSize, Vjl.Binary64.ofBits, Vjl.Binary64.neg_mk,
    FloatUnary.apply, FloatBinary.apply, and_assoc, Outcome.or_negative,
    Outcome.or_positive, Outcome.or_opposite_le, Outcome.or_opposite_lt, Outcome.bool_cases,
    Outcome.eq_decision, Outcome.decision_eq, $h:ident])

open Lean Meta in
private partial def collectQuantified (e : Expr) : StateT (Array Expr) MetaM Unit := do
  if !e.hasLooseBVars && ((e.isForall && !e.isArrow) || e.isAppOfArity ``Exists 2) then
    if ← isProp e then
      unless (← get).contains e do modify (·.push e)
      return
  match e with
  | .app f a => collectQuantified f; collectQuantified a
  | .forallE _ d b _ => collectQuantified d; collectQuantified b
  | .lam _ d b _ => collectQuantified d; collectQuantified b
  | .mdata _ b => collectQuantified b
  | _ => pure ()

open Lean Meta Elab Tactic in
elab "vjl_abstract_quantifiers" : tactic => withMainContext do
  let goal ← getMainGoal
  let ((), atoms) ← (collectQuantified (← instantiateMVars (← goal.getType))).run #[]
  if atoms.isEmpty then throwError "vjl_abstract_quantifiers: no quantified proposition"
  let (_, g) ← goal.generalize (atoms.map fun e => { expr := e })
  replaceMainGoal [g]

open Vjl.Contract in
macro "vjl_contract_simp_with" h:ident : tactic => `(tactic|
  set_option backward.isDefEq.respectTransparency.types false in
  first
  | rfl
  | vjl_contract_reduce $h:ident <;> first
    | rfl
    | lia
    | (apply congrArg List.sum; apply List.map_congr_left; intro i hi
       try simp only [Vjl.mem_irange] at hi
       first
       | grind
       | (apply ite_congr
          · apply propext; vjl_contract_reduce $h:ident <;> grind
          · intro; rfl
          · intro; rfl))
    | (vjl_abstract_quantifiers; grind)
    | grind (splits := 30))

open Vjl.Contract in
macro "vjl_contract_value_domain_simp" : tactic => `(tactic|
  set_option backward.isDefEq.respectTransparency.types false in
  first
  | rfl
  | (simp +contextual [Expr.denote, IntOp.apply, Relation.apply, BoolOp.apply, bitResult,
      Vjl.Binary64.zero, Vjl.Binary64.infinity, Vjl.Binary64.nan, Vjl.Binary64.pack,
      Vjl.Binary64.signMask, Vjl.Binary64.fractionSize, Vjl.Binary64.ofBits, Vjl.Binary64.neg_mk,
      FloatUnary.apply, FloatBinary.apply, and_assoc, Outcome.or_negative,
      Outcome.or_positive] <;> first | rfl | lia | grind)
  | (simp +contextual [Expr.denote, IntOp.apply, Relation.apply, BoolOp.apply, bitResult,
      FloatUnary.apply, FloatBinary.apply, and_assoc, Outcome.or_negative, Outcome.or_positive,
      Vjl.IntTy.InRange, Vjl.IntTy.min, Vjl.IntTy.max, Vjl.IntTy.signed, Vjl.IntTy.bits] <;> first | rfl | lia | grind)
  | (simp [Expr.denote, IntOp.apply, Relation.apply, BoolOp.apply, bitResult, FloatUnary.apply,
      FloatBinary.apply, and_assoc, Outcome.or_negative, Outcome.or_positive, -and_imp]
     refine forall_congr' fun _ => imp_congr_right fun _ => ?_
     simp +contextual [and_assoc]
     grind)
  | vjl_contract_simp_with Vjl.Contract.Outcome.or_positive)


open Lean Meta in
run_meta for n in [``Vjl.Contract.Expr.denote, ``Vjl.Contract.IntOp.apply, ``Vjl.Contract.Relation.apply,
    ``Vjl.Contract.BoolOp.apply, ``Vjl.Contract.bitResult, ``Vjl.Contract.FloatUnary.apply,
    ``Vjl.Contract.FloatBinary.apply] do
  discard <| getEqnsFor? n
