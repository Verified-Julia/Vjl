/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Contract
import Vjl.Proof.Bitwise
import Vjl.Model.ContractLibrary

namespace Vjl.Contract.Eval

open Outcome

def Conj : List Prop → Prop
  | [] => True
  | [p] => p
  | p :: q :: ps => p ∧ Conj (q :: ps)

theorem conj_cons (p : Prop) : ∀ ps : List Prop, Conj (p :: ps) ↔ p ∧ Conj ps
  | [] => (iff_of_eq (and_true p)).symm
  | _ :: _ => Iff.rfl

theorem conj_append : ∀ xs ys : List Prop, Conj (xs ++ ys) ↔ Conj xs ∧ Conj ys
  | [], _ => (iff_of_eq (true_and _)).symm
  | p :: ps, ys => by
    rw [List.cons_append, conj_cons, conj_cons, conj_append ps ys, and_assoc]

theorem conj_drop (xs ys : List Prop) {p : Prop} (hp : p) : Conj (xs ++ p :: ys) ↔ Conj (xs ++ ys) := by
  rw [conj_append, conj_append, conj_cons]
  exact and_congr_right fun _ => ⟨fun h => h.2, fun h => ⟨hp, h⟩⟩

theorem conj_single (p : Prop) : Conj [p] ↔ p := Iff.rfl

structure Sum {α : Type} (o : Outcome α) (v : α) (d : Prop) : Prop where
  value : o.value = v
  defined : o.defined ↔ d

structure PSum (o : Outcome Bool) (t f d : Prop) : Prop where
  holds : o.Holds ↔ t
  refutes : o.Refutes ↔ f
  defined : o.defined ↔ d

theorem refutes_not_holds {c : Outcome Bool} (h : c.Refutes) : ¬c.Holds := fun h' => by
  have e := h.2.symm.trans h'.2
  cases e

theorem sum_atom {α : Type} (o : Outcome α) : Sum o o.value (Conj [o.defined]) := ⟨rfl, Iff.rfl⟩

theorem sum_pure {α : Type} (x : α) : Sum (pure x) x (Conj []) := ⟨rfl, Iff.rfl⟩

theorem sum_checked {α : Type} (x : α) (p : Prop) [Decidable p] : Sum (checked x p) x (Conj [p]) :=
  ⟨rfl, Iff.rfl⟩

theorem sum_checked_true {α : Type} (x : α) (p : Prop) [Decidable p] (hp : p) : Sum (checked x p) x (Conj []) :=
  ⟨rfl, iff_true_intro hp⟩

theorem sum_bind {α β : Type} {x : Outcome α} {f : α → Outcome β} {v : α} {w : β} {xs ys : List Prop}
    (hx : Sum x v (Conj xs)) (hf : Sum (f v) w (Conj ys)) : Sum (x.bind f) w (Conj (xs ++ ys)) := by
  obtain ⟨hv, hd⟩ := hx
  obtain ⟨hw, he⟩ := hf
  refine ⟨?_, ?_⟩
  · show (f x.value).value = w
    rw [hv]
    exact hw
  · show x.defined ∧ (f x.value).defined ↔ _
    rw [hv, conj_append]
    exact and_congr hd he

theorem sum_eq {α : Type} {o o' : Outcome α} {v : α} {d : Prop} (h : o = o') (hs : Sum o' v d) : Sum o v d :=
  h ▸ hs

theorem sum_value {α : Type} {o : Outcome α} {v w : α} {d : Prop} (hs : Sum o v d) (h : v = w) : Sum o w d :=
  ⟨hs.1.trans h, hs.2⟩

theorem sum_defined {α : Type} {o : Outcome α} {v : α} {d e : Prop} (hs : Sum o v d) (h : d ↔ e) : Sum o v e :=
  ⟨hs.1, hs.2.trans h⟩

theorem sum_of_eval {α : Type} {o : Outcome α} {x : α} {p : Prop} [Decidable p] (h : o = checked x p) :
    Sum o x (Conj [p]) :=
  h ▸ sum_checked x p

theorem sum_ite_pos {α : Type} {c : Prop} [Decidable c] {a b : Outcome α} {v : α} {d : Prop} (hc : c)
    (h : Sum a v d) : Sum (if c then a else b) v d := by
  have e : (if c then a else b) = a := by simp [hc]
  rw [e]
  exact h

theorem sum_branch {α : Type} {c : Outcome Bool} {x y : Unit → Outcome α} {t f d : Prop} [Decidable t]
    {va vb : α} {xs ys : List Prop} (hc : PSum c t f d)
    (ha : t → Sum (x ()) va (Conj xs)) (hb : ¬t → Sum (y ()) vb (Conj ys)) :
    Sum (branch c x y) (if t then va else vb) (Conj [d, t → Conj xs, f → Conj ys]) := by
  refine ⟨?_, ?_⟩
  · rw [branch_value]
    exact ite_congr (propext hc.holds) (fun h => (ha h).value) (fun h => (hb h).value)
  · rw [branch_defined]
    show _ ↔ d ∧ (t → Conj xs) ∧ (f → Conj ys)
    refine and_congr hc.defined (and_congr ?_ ?_)
    · rw [hc.holds]
      exact imp_congr_right fun h => (ha h).defined
    · rw [hc.refutes]
      exact imp_congr_right fun h =>
        (hb fun ht => refutes_not_holds (hc.refutes.mpr h) (hc.holds.mpr ht)).defined

theorem domain_iff {o : Outcome Bool} {t f d X : Prop} (hc : PSum o t f d) :
    d ∧ (t → X) ∧ (f → False) ↔ t ∧ X := by
  constructor
  · rintro ⟨hd, hx, hf⟩
    have hdef := hc.defined.mpr hd
    cases hv : o.value
    · exact absurd (hc.refutes.mp ⟨hdef, hv⟩) hf
    · have ht := hc.holds.mp ⟨hdef, hv⟩
      exact ⟨ht, hx ht⟩
  · rintro ⟨ht, hx⟩
    exact ⟨hc.defined.mp (hc.holds.mpr ht).1, fun _ => hx,
      fun hf => refutes_not_holds (hc.refutes.mpr hf) (hc.holds.mpr ht)⟩

theorem sum_branch_undefined {α : Type} {c : Outcome Bool} {x y : Unit → Outcome α} {t f d : Prop} [Decidable t]
    {va vb : α} {xs : List Prop} (hc : PSum c t f d)
    (ha : t → Sum (x ()) va (Conj xs)) (hb : ¬t → Sum (y ()) vb (Conj [False])) :
    Sum (branch c x y) (if t then va else vb) (Conj [t, t → Conj xs]) :=
  sum_defined (sum_branch hc ha hb)
    ((domain_iff hc).trans ⟨fun ⟨h, hx⟩ => ⟨h, fun _ => hx⟩, fun ⟨h, hx⟩ => ⟨h, hx h⟩⟩)

theorem sum_truthValue {c : Outcome Bool} {t f d : Prop} [Decidable t] (hc : PSum c t f d) :
    Sum c.truthValue (decide t) (Conj [d]) :=
  ⟨decide_eq_decide.mpr hc.holds, hc.defined⟩

theorem sum_mapList {α : Type u} {β : Type} {vs : List α} {g : α → Outcome β} {V : α → β}
    {D : α → Prop} (h : ∀ x ∈ vs, Sum (g x) (V x) (D x)) :
    Sum (mapList vs g) (vs.map V) (Conj [∀ x ∈ vs, D x]) :=
  ⟨List.map_congr_left fun x hx => (h x hx).value,
    forall_congr' fun x => imp_congr_right fun hx => (h x hx).defined⟩

theorem psum_of_sum {o : Outcome Bool} {v : Bool} {xs : List Prop} (h : Sum o v (Conj xs)) :
    PSum o (Conj (xs ++ [v = true])) (Conj (xs ++ [v = false])) (Conj xs) := by
  obtain ⟨hv, hd⟩ := h
  refine ⟨?_, ?_, hd⟩
  · show o.defined ∧ o.value = true ↔ _
    rw [conj_append, hv]
    exact and_congr hd Iff.rfl
  · show o.defined ∧ o.value = false ↔ _
    rw [conj_append, hv]
    exact and_congr hd Iff.rfl

theorem psum_bool {o : Outcome Bool} {v : Bool} {xs : List Prop} (h : Sum o v (Conj xs)) :
    PSum o (Conj (xs ++ [v = true])) (Conj (xs ++ [¬(v = true)])) (Conj xs) := by
  obtain ⟨hv, hd⟩ := h
  refine ⟨?_, ?_, hd⟩
  · show o.defined ∧ o.value = true ↔ _
    rw [conj_append, hv]
    exact and_congr hd Iff.rfl
  · show o.defined ∧ o.value = false ↔ _
    rw [conj_append, hv]
    exact and_congr hd (by cases v <;> simp [Conj])

theorem psum_not_bool {o : Outcome Bool} {v : Bool} {xs : List Prop} (h : Sum o (!v) (Conj xs)) :
    PSum o (Conj (xs ++ [v = false])) (Conj (xs ++ [¬(v = false)])) (Conj xs) := by
  obtain ⟨hv, hd⟩ := h
  refine ⟨?_, ?_, hd⟩
  · show o.defined ∧ o.value = true ↔ _
    rw [conj_append, hv]
    exact and_congr hd (by cases v <;> simp [Conj])
  · show o.defined ∧ o.value = false ↔ _
    rw [conj_append, hv]
    exact and_congr hd (by cases v <;> simp [Conj])

theorem psum_decide {o : Outcome Bool} {p : Prop} [Decidable p] {xs : List Prop} (h : Sum o (decide p) (Conj xs)) :
    PSum o (Conj (xs ++ [p])) (Conj (xs ++ [¬p])) (Conj xs) := by
  obtain ⟨hv, hd⟩ := h
  refine ⟨?_, ?_, hd⟩
  · show o.defined ∧ o.value = true ↔ _
    rw [conj_append, hv]
    exact and_congr hd decide_eq_true_iff
  · show o.defined ∧ o.value = false ↔ _
    rw [conj_append, hv]
    exact and_congr hd decide_eq_false_iff_not

theorem psum_defined {o : Outcome Bool} {t f d d' : Prop} (h : PSum o t f d) (hd : d ↔ d') : PSum o t f d' :=
  ⟨h.1, h.2, h.3.trans hd⟩

theorem psum_total {o : Outcome Bool} {t f : Prop} (h : PSum o t f (Conj [])) : PSum o t (¬t) (Conj []) :=
  ⟨h.1, (refutes_total o (h.3.mpr trivial)).trans (not_congr h.1), h.3⟩

theorem psum_true : PSum (Expr.denote (.boolean true)) True False (Conj []) :=
  ⟨by simp [Expr.denote, Holds, Outcome.pure], by simp [Expr.denote, Refutes, Outcome.pure], Iff.rfl⟩

theorem psum_false : PSum (Expr.denote (.boolean false)) False True (Conj []) :=
  ⟨by simp [Expr.denote, Holds, Outcome.pure], by simp [Expr.denote, Refutes, Outcome.pure], Iff.rfl⟩

theorem psum_eval {o : Outcome Bool} {t f d : Prop} (ht : o.Holds ↔ t) (hf : o.Refutes ↔ f) (hd : o.defined ↔ d) :
    PSum o t f d :=
  ⟨ht, hf, hd⟩

theorem psum_bind {α : Type} {x : Outcome α} {g : α → Outcome Bool} {v : α} {xs : List Prop} {t f d : Prop}
    (hx : Sum x v (Conj xs)) (hg : PSum (g v) t f d) :
    PSum (x.bind g) (Conj (xs ++ [t])) (Conj (xs ++ [f])) (Conj [Conj xs, d]) := by
  obtain ⟨hv, hd⟩ := hx
  refine ⟨?_, ?_, ?_⟩
  · rw [bind_holds, hv, conj_append]
    exact and_congr hd hg.holds
  · rw [bind_refutes, hv, conj_append]
    exact and_congr hd hg.refutes
  · rw [bind_defined, hv]
    exact and_congr hd hg.defined

theorem psum_not {a : Expr Id Bool} {t f d : Prop} (h : PSum (Expr.denote a) t f d) :
    PSum (Expr.denote (.not a)) f t d := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Expr.denote, not_holds]
    exact h.refutes
  · rw [Expr.denote, not_refutes]
    exact h.holds
  · rw [Expr.denote, bind_defined]
    exact (and_iff_left trivial).trans h.defined

theorem psum_ne {a : Expr Id Bool} {p : Prop} [Decidable p] {xs : List Prop}
    (h : Sum (Expr.denote a) (decide p) (Conj xs)) :
    PSum (Expr.denote (.not a)) (Conj (xs ++ [¬p])) (Conj (xs ++ [¬¬p])) (Conj xs) := by
  have hp := psum_not (psum_decide h)
  refine ⟨hp.holds, hp.refutes.trans ?_, hp.defined⟩
  rw [conj_append, conj_append]
  exact and_congr_right fun _ => Classical.not_not.symm

theorem psum_andThen {a b : Expr Id Bool} {ta fa da tb fb db : Prop}
    (ha : PSum (Expr.denote a) ta fa da) (hb : ta → PSum (Expr.denote b) tb fb db) :
    PSum (Expr.denote (.andThen a b)) (Conj [ta, tb]) (fa ∨ ta ∧ fb) (Conj [da, ta → db]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Expr.denote, branch_holds]
    show _ ↔ ta ∧ tb
    constructor
    · rintro (⟨h1, h2⟩ | ⟨_, h2⟩)
      · exact ⟨ha.holds.mp h1, (hb (ha.holds.mp h1)).holds.mp h2⟩
      · exact absurd h2 (by simp [Holds, Outcome.pure])
    · rintro ⟨h1, h2⟩
      exact Or.inl ⟨ha.holds.mpr h1, (hb h1).holds.mpr h2⟩
  · rw [Expr.denote, seq_and_false]
    exact or_congr ha.refutes ⟨fun ⟨h1, h2⟩ => ⟨ha.holds.mp h1, (hb (ha.holds.mp h1)).refutes.mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨ha.holds.mpr h1, (hb h1).refutes.mpr h2⟩⟩
  · rw [Expr.denote, seq_and_defined]
    show _ ↔ da ∧ (ta → db)
    exact and_congr ha.defined ⟨fun h h1 => (hb h1).defined.mp (h (ha.holds.mpr h1)),
      fun h h1 => (hb (ha.holds.mp h1)).defined.mpr (h (ha.holds.mp h1))⟩

theorem psum_andThen_total {a b : Expr Id Bool} {ta tb fb db : Prop}
    (ha : PSum (Expr.denote a) ta (¬ta) (Conj [])) (hb : ta → PSum (Expr.denote b) tb fb db) :
    PSum (Expr.denote (.andThen a b)) (Conj [ta, tb]) (¬ta ∨ fb) (Conj [ta → db]) := by
  have h := psum_andThen ha hb
  refine ⟨h.holds, h.refutes.trans ?_, h.defined.trans ?_⟩
  · by_cases hta : ta <;> simp [hta]
  · show True ∧ (ta → db) ↔ (ta → db)
    exact iff_of_eq (true_and _)

theorem psum_orElse {a b : Expr Id Bool} {ta fa da tb fb db : Prop}
    (ha : PSum (Expr.denote a) ta fa da) (hb : fa → PSum (Expr.denote b) tb fb db) :
    PSum (Expr.denote (.orElse a b)) (ta ∨ fa ∧ tb) (Conj [fa, fb]) (Conj [da, fa → db]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Expr.denote, seq_or_true]
    exact or_congr ha.holds ⟨fun ⟨h1, h2⟩ => ⟨ha.refutes.mp h1, (hb (ha.refutes.mp h1)).holds.mp h2⟩,
      fun ⟨h1, h2⟩ => ⟨ha.refutes.mpr h1, (hb h1).holds.mpr h2⟩⟩
  · rw [Expr.denote, branch_refutes]
    show _ ↔ fa ∧ fb
    constructor
    · rintro (⟨_, h2⟩ | ⟨h1, h2⟩)
      · exact absurd h2 (by simp [Refutes, Outcome.pure])
      · exact ⟨ha.refutes.mp h1, (hb (ha.refutes.mp h1)).refutes.mp h2⟩
    · rintro ⟨h1, h2⟩
      exact Or.inr ⟨ha.refutes.mpr h1, (hb h1).refutes.mpr h2⟩
  · rw [Expr.denote, seq_or_defined]
    show _ ↔ da ∧ (fa → db)
    exact and_congr ha.defined ⟨fun h h1 => (hb h1).defined.mp (h (ha.refutes.mpr h1)),
      fun h h1 => (hb (ha.refutes.mp h1)).defined.mpr (h (ha.refutes.mp h1))⟩

theorem psum_orElse_total {a b : Expr Id Bool} {ta tb fb db : Prop}
    (ha : PSum (Expr.denote a) ta (¬ta) (Conj [])) (hb : ¬ta → PSum (Expr.denote b) tb fb db) :
    PSum (Expr.denote (.orElse a b)) (ta ∨ tb) (Conj [¬ta, fb]) (Conj [¬ta → db]) := by
  have h := psum_orElse ha hb
  refine ⟨h.holds.trans ?_, h.refutes, h.defined.trans ?_⟩
  · by_cases hta : ta <;> simp [hta]
  · show True ∧ (¬ta → db) ↔ (¬ta → db)
    exact iff_of_eq (true_and _)

theorem psum_cond {c a b : Expr Id Bool} {tc fc dc ta fa da tb fb db : Prop}
    (hc : PSum (Expr.denote c) tc fc dc) (ha : tc → PSum (Expr.denote a) ta fa da)
    (hb : fc → PSum (Expr.denote b) tb fb db) :
    PSum (Expr.denote (.cond c a b)) (tc ∧ ta ∨ fc ∧ tb) (tc ∧ fa ∨ fc ∧ fb) (Conj [dc, tc → da, fc → db]) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [Expr.denote, branch_holds]
    exact or_congr ⟨fun ⟨h1, h2⟩ => ⟨hc.holds.mp h1, (ha (hc.holds.mp h1)).holds.mp h2⟩,
        fun ⟨h1, h2⟩ => ⟨hc.holds.mpr h1, (ha h1).holds.mpr h2⟩⟩
      ⟨fun ⟨h1, h2⟩ => ⟨hc.refutes.mp h1, (hb (hc.refutes.mp h1)).holds.mp h2⟩,
        fun ⟨h1, h2⟩ => ⟨hc.refutes.mpr h1, (hb h1).holds.mpr h2⟩⟩
  · rw [Expr.denote, branch_refutes]
    exact or_congr ⟨fun ⟨h1, h2⟩ => ⟨hc.holds.mp h1, (ha (hc.holds.mp h1)).refutes.mp h2⟩,
        fun ⟨h1, h2⟩ => ⟨hc.holds.mpr h1, (ha h1).refutes.mpr h2⟩⟩
      ⟨fun ⟨h1, h2⟩ => ⟨hc.refutes.mp h1, (hb (hc.refutes.mp h1)).refutes.mp h2⟩,
        fun ⟨h1, h2⟩ => ⟨hc.refutes.mpr h1, (hb h1).refutes.mpr h2⟩⟩
  · rw [Expr.denote, branch_defined]
    show _ ↔ dc ∧ (tc → da) ∧ (fc → db)
    refine and_congr hc.defined (and_congr ?_ ?_)
    · exact ⟨fun h h1 => (ha h1).defined.mp (h (hc.holds.mpr h1)),
        fun h h1 => (ha (hc.holds.mp h1)).defined.mpr (h (hc.holds.mp h1))⟩
    · exact ⟨fun h h1 => (hb h1).defined.mp (h (hc.refutes.mpr h1)),
        fun h h1 => (hb (hc.refutes.mp h1)).defined.mpr (h (hc.refutes.mp h1))⟩

theorem psum_undefined {p : Prop} (i : Inhabited Bool) :
    p → PSum (Expr.denote (@Expr.undefined Id Bool i)) False False False :=
  fun _ => ⟨⟨fun h => h.1, False.elim⟩, ⟨fun h => h.1, False.elim⟩, Iff.rfl⟩

theorem psum_cond_undefined {c a : Expr Id Bool} {tc fc dc ta fa da : Prop} (i : Inhabited Bool)
    (hc : PSum (Expr.denote c) tc fc dc) (ha : tc → PSum (Expr.denote a) ta fa da) :
    PSum (Expr.denote (.cond c a (@Expr.undefined Id Bool i))) (tc ∧ ta) (tc ∧ fa) (Conj [tc, da]) := by
  have h := psum_cond hc ha (psum_undefined i)
  refine ⟨h.holds.trans ?_, h.refutes.trans ?_, h.defined.trans ((domain_iff hc).trans Iff.rfl)⟩
  · exact ⟨fun h => h.elim id (fun h => h.2.elim), Or.inl⟩
  · exact ⟨fun h => h.elim id (fun h => h.2.elim), Or.inl⟩

theorem psum_cond_total {c a b : Expr Id Bool} {tc ta fa da tb fb db : Prop}
    (hc : PSum (Expr.denote c) tc (¬tc) (Conj [])) (ha : tc → PSum (Expr.denote a) ta fa da)
    (hb : ¬tc → PSum (Expr.denote b) tb fb db) :
    PSum (Expr.denote (.cond c a b)) (Conj [tc → ta, ¬tc → tb]) (Conj [tc → fa, ¬tc → fb])
      (Conj [tc → da, ¬tc → db]) := by
  have h := psum_cond hc ha hb
  refine ⟨h.holds.trans ?_, h.refutes.trans ?_, h.defined.trans ?_⟩
  · show _ ↔ (tc → ta) ∧ (¬tc → tb)
    by_cases htc : tc <;> simp [htc]
  · show _ ↔ (tc → fa) ∧ (¬tc → fb)
    by_cases htc : tc <;> simp [htc]
  · show True ∧ (tc → da) ∧ (¬tc → db) ↔ (tc → da) ∧ (¬tc → db)
    exact iff_of_eq (true_and _)

theorem psum_letE {α : Type} {x : Expr Id α} {body : α → Expr Id Bool} {v : α} {xs : List Prop} {t f d : Prop}
    (hx : Sum (Expr.denote x) v (Conj xs)) (hb : PSum (Expr.denote (body v)) t f d) :
    PSum (Expr.denote (.letE x body)) (Conj (xs ++ [t])) (Conj (xs ++ [f])) (Conj [Conj xs, d]) := by
  rw [Expr.denote]
  exact psum_bind hx hb

theorem psum_call {α : Type} {id : String} {g : α → Outcome Bool} {r : α → Option Bool} {args : Expr Id α} {v : α}
    {xs : List Prop} {t f d : Prop} (hx : Sum (Expr.denote args) v (Conj xs)) (hg : PSum (g v) t f d) :
    PSum (Expr.denote (.call id g r args)) (Conj (xs ++ [t])) (Conj (xs ++ [f])) (Conj [Conj xs, d]) := by
  rw [Expr.denote]
  exact psum_bind hx hg

theorem psum_mem_irange {o : Outcome Bool} {x lo hi : Int} [Decidable (x ∈ irange lo hi)] {xs : List Prop}
    (h : Sum o (decide (x ∈ irange lo hi)) (Conj xs)) :
    PSum o (Conj (xs ++ [lo ≤ x ∧ x ≤ hi])) (Conj (xs ++ [¬(lo ≤ x ∧ x ≤ hi)])) (Conj xs) := by
  have hp := psum_decide h
  refine ⟨hp.holds.trans ?_, hp.refutes.trans ?_, hp.defined⟩ <;> rw [conj_append, conj_append, mem_irange]

theorem psum_length_zero {α : Type} {o : Outcome Bool} {l : List α} [Decidable ((l.length : Int) = 0)]
    {xs : List Prop} (h : Sum o (decide ((l.length : Int) = 0)) (Conj xs)) :
    PSum o (Conj (xs ++ [l.length = 0])) (Conj (xs ++ [¬(l.length = 0)])) (Conj xs) := by
  have hp := psum_decide h
  refine ⟨hp.holds.trans ?_, hp.refutes.trans ?_, hp.defined⟩ <;> rw [conj_append, conj_append, Int.natCast_eq_zero]

theorem fmod_two (a : Int) : a.fmod 2 = a % 2 := by
  rw [Int.fmod_eq_emod]
  simp

theorem psum_parity {o : Outcome Bool} {a k : Int} [Decidable (a.fmod 2 = k)] {xs : List Prop}
    (h : Sum o (decide (a.fmod 2 = k)) (Conj xs)) :
    PSum o (Conj (xs ++ [a % 2 = k])) (Conj (xs ++ [¬(a % 2 = k)])) (Conj xs) := by
  have hp := psum_decide h
  refine ⟨hp.holds.trans ?_, hp.refutes.trans ?_, hp.defined⟩ <;> rw [conj_append, conj_append, fmod_two]

theorem scan_unfold (total keep : Bool) (xs : List Int) (g : Int → Outcome Bool) :
    (if total = true then totalScan else scan) keep xs g = scan keep xs g := by
  cases total <;> rfl

theorem psum_scan_true {total : Bool} {a b : Expr Id Int} {g : Int → Expr Id Bool} {lo hi : Int}
    {xs ys : List Prop} {T F D : Int → Prop}
    (ha : Sum (Expr.denote a) lo (Conj xs)) (hb : Sum (Expr.denote b) hi (Conj ys))
    (hg : ∀ x ∈ irange lo hi, PSum (Expr.denote (g x)) (T x) (F x) (D x)) :
    PSum (Expr.denote (.scan true total a b g))
      (Conj (xs ++ ys ++ [∀ x ∈ irange lo hi, T x]))
      (Conj (xs ++ ys ++ [∃ x ∈ irange lo hi, F x ∧ ∀ y ∈ irange lo hi, y < x → T y]))
      (Conj [Conj (xs ++ ys), ∀ x ∈ irange lo hi, (∀ y ∈ irange lo hi, y < x → T y) → D x]) := by
  obtain ⟨hlo, hdlo⟩ := ha
  obtain ⟨hhi, hdhi⟩ := hb
  have core : PSum (scan true (irange lo hi) fun i => Expr.denote (g i)) (∀ x ∈ irange lo hi, T x)
      (∃ x ∈ irange lo hi, F x ∧ ∀ y ∈ irange lo hi, y < x → T y)
      (∀ x ∈ irange lo hi, (∀ y ∈ irange lo hi, y < x → T y) → D x) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [scan_all_true]
      exact forall_congr' fun x => imp_congr_right fun hx => (hg x hx).holds
    · rw [scan_all_false]
      refine exists_congr fun x => and_congr_right fun hx => and_congr (hg x hx).refutes ?_
      exact forall_congr' fun y => imp_congr_right fun hy => imp_congr_right fun _ => (hg y hy).holds
    · rw [scan_defined]
      refine forall_congr' fun x => imp_congr_right fun hx => imp_congr ?_ (hg x hx).defined
      exact forall_congr' fun y => imp_congr_right fun hy => imp_congr_right fun _ => (hg y hy).holds
  have hs := psum_bind (x := Expr.denote a) (g := fun lo => (Expr.denote b).bind fun hi =>
      (if total = true then totalScan else scan) true (irange lo hi) fun i => Expr.denote (g i))
    (v := lo) (xs := xs) ⟨hlo, hdlo⟩
    (psum_bind (x := Expr.denote b) (v := hi) (xs := ys) ⟨hhi, hdhi⟩ (by rw [scan_unfold]; exact core))
  rw [Expr.denote]
  refine ⟨hs.holds.trans ?_, hs.refutes.trans ?_, hs.defined.trans ?_⟩
  · simp only [conj_append, conj_single, and_assoc]
  · simp only [conj_append, conj_single, and_assoc]
  · show Conj xs ∧ (Conj ys ∧ _) ↔ Conj (xs ++ ys) ∧ _
    rw [conj_append, and_assoc]

theorem psum_scan_true_total {total : Bool} {a b : Expr Id Int} {g : Int → Expr Id Bool} {lo hi : Int}
    {xs ys : List Prop} {T : Int → Prop}
    (ha : Sum (Expr.denote a) lo (Conj xs)) (hb : Sum (Expr.denote b) hi (Conj ys))
    (hg : ∀ x ∈ irange lo hi, PSum (Expr.denote (g x)) (T x) (¬T x) (Conj [])) :
    PSum (Expr.denote (.scan true total a b g))
      (Conj (xs ++ ys ++ [∀ x ∈ irange lo hi, T x]))
      (Conj (xs ++ ys ++ [∃ x ∈ irange lo hi, ¬T x]))
      (Conj [Conj (xs ++ ys)]) := by
  have h := psum_scan_true (total := total) ha hb hg
  refine ⟨h.holds, h.refutes.trans ?_, h.defined.trans ?_⟩
  · simp only [conj_append, conj_single]
    refine and_congr_right fun _ => ⟨fun ⟨x, hx, h1, _⟩ => ⟨x, hx, h1⟩, fun ⟨x, hx, h1⟩ => ?_⟩
    have := (Outcome.exists_stop (keep := true) (f := fun i => Expr.denote (g i)) (irange_ordered lo hi)
      (fun k hk => (hg k hk).defined.mpr trivial)).mpr ⟨x, hx, ((hg x hx).refutes.mpr h1)⟩
    obtain ⟨z, hz, h2, h3⟩ := this
    exact ⟨z, hz, (hg z hz).refutes.mp h2, fun y hy hyz => (hg y hy).holds.mp (h3 y hy hyz)⟩
  · show Conj (xs ++ ys) ∧ _ ↔ Conj (xs ++ ys)
    exact and_iff_left fun _ _ _ => trivial

theorem psum_scan_false {total : Bool} {a b : Expr Id Int} {g : Int → Expr Id Bool} {lo hi : Int}
    {xs ys : List Prop} {T F D : Int → Prop}
    (ha : Sum (Expr.denote a) lo (Conj xs)) (hb : Sum (Expr.denote b) hi (Conj ys))
    (hg : ∀ x ∈ irange lo hi, PSum (Expr.denote (g x)) (T x) (F x) (D x)) :
    PSum (Expr.denote (.scan false total a b g))
      (Conj (xs ++ ys ++ [∃ x ∈ irange lo hi, T x ∧ ∀ y ∈ irange lo hi, y < x → F y]))
      (Conj (xs ++ ys ++ [∀ x ∈ irange lo hi, F x]))
      (Conj [Conj (xs ++ ys), ∀ x ∈ irange lo hi, (∀ y ∈ irange lo hi, y < x → F y) → D x]) := by
  obtain ⟨hlo, hdlo⟩ := ha
  obtain ⟨hhi, hdhi⟩ := hb
  have core : PSum (scan false (irange lo hi) fun i => Expr.denote (g i))
      (∃ x ∈ irange lo hi, T x ∧ ∀ y ∈ irange lo hi, y < x → F y) (∀ x ∈ irange lo hi, F x)
      (∀ x ∈ irange lo hi, (∀ y ∈ irange lo hi, y < x → F y) → D x) := by
    refine ⟨?_, ?_, ?_⟩
    · rw [scan_any_true]
      refine exists_congr fun x => and_congr_right fun hx => and_congr (hg x hx).holds ?_
      exact forall_congr' fun y => imp_congr_right fun hy => imp_congr_right fun _ => (hg y hy).refutes
    · rw [scan_any_false]
      exact forall_congr' fun x => imp_congr_right fun hx => (hg x hx).refutes
    · rw [scan_defined]
      refine forall_congr' fun x => imp_congr_right fun hx => imp_congr ?_ (hg x hx).defined
      exact forall_congr' fun y => imp_congr_right fun hy => imp_congr_right fun _ => (hg y hy).refutes
  have hs := psum_bind (x := Expr.denote a) (g := fun lo => (Expr.denote b).bind fun hi =>
      (if total = true then totalScan else scan) false (irange lo hi) fun i => Expr.denote (g i))
    (v := lo) (xs := xs) ⟨hlo, hdlo⟩
    (psum_bind (x := Expr.denote b) (v := hi) (xs := ys) ⟨hhi, hdhi⟩ (by rw [scan_unfold]; exact core))
  rw [Expr.denote]
  refine ⟨hs.holds.trans ?_, hs.refutes.trans ?_, hs.defined.trans ?_⟩
  · simp only [conj_append, conj_single, and_assoc]
  · simp only [conj_append, conj_single, and_assoc]
  · show Conj xs ∧ (Conj ys ∧ _) ↔ Conj (xs ++ ys) ∧ _
    rw [conj_append, and_assoc]

theorem psum_scan_false_total {total : Bool} {a b : Expr Id Int} {g : Int → Expr Id Bool} {lo hi : Int}
    {xs ys : List Prop} {T : Int → Prop}
    (ha : Sum (Expr.denote a) lo (Conj xs)) (hb : Sum (Expr.denote b) hi (Conj ys))
    (hg : ∀ x ∈ irange lo hi, PSum (Expr.denote (g x)) (T x) (¬T x) (Conj [])) :
    PSum (Expr.denote (.scan false total a b g))
      (Conj (xs ++ ys ++ [∃ x ∈ irange lo hi, T x]))
      (Conj (xs ++ ys ++ [∀ x ∈ irange lo hi, ¬T x]))
      (Conj [Conj (xs ++ ys)]) := by
  have h := psum_scan_false (total := total) ha hb hg
  refine ⟨h.holds.trans ?_, h.refutes, h.defined.trans ?_⟩
  · simp only [conj_append, conj_single]
    refine and_congr_right fun _ => ⟨fun ⟨x, hx, h1, _⟩ => ⟨x, hx, h1⟩, fun ⟨x, hx, h1⟩ => ?_⟩
    have := (Outcome.exists_stop (keep := false) (f := fun i => Expr.denote (g i)) (irange_ordered lo hi)
      (fun k hk => (hg k hk).defined.mpr trivial)).mpr ⟨x, hx, ((hg x hx).holds.mpr h1)⟩
    obtain ⟨z, hz, h2, h3⟩ := this
    exact ⟨z, hz, (hg z hz).holds.mp h2, fun y hy hyz => (hg y hy).refutes.mp (h3 y hy hyz)⟩
  · show Conj (xs ++ ys) ∧ _ ↔ Conj (xs ++ ys)
    exact and_iff_left fun _ _ _ => trivial

theorem bitResult_and (t : IntTy) (a b : Int) :
    bitResult t .and a b = pure (t.wrap (BitOp.apply t .and a b)) := rfl

theorem bitResult_or (t : IntTy) (a b : Int) :
    bitResult t .or a b = pure (t.wrap (BitOp.apply t .or a b)) := rfl

theorem bitResult_xor (t : IntTy) (a b : Int) :
    bitResult t .xor a b = pure (t.wrap (BitOp.apply t .xor a b)) := rfl

theorem bitResult_shl (t : IntTy) (a b : Int) :
    bitResult t .shl a b = checked (t.wrap (BitOp.apply t .shl a b)) (0 ≤ b ∧ IntTy.i64.InRange b) := rfl

theorem bitResult_lshr (t : IntTy) (a b : Int) :
    bitResult t .lshr a b = checked (t.wrap (BitOp.apply t .lshr a b)) (0 ≤ b ∧ IntTy.i64.InRange b) := rfl

theorem bitResult_ashr (t : IntTy) (a b : Int) :
    bitResult t .ashr a b =
      checked (t.wrap (BitOp.apply t .ashr a b)) ((0 ≤ b ∧ IntTy.i64.InRange b) ∧ t.InRange a) := rfl

theorem lt_of_values {x y : Outcome Int} {a b : Int} (hx : x.value = a) (hy : y.value = b) (h : a.toNat < b.toNat) :
    x.value.toNat < y.value.toNat := by
  rw [hx, hy]
  exact h

theorem value_true_iff_of {o : Outcome Bool} {v w : Bool} {d : Prop} (h : Sum o v d) (e : v = w) :
    o.value = true ↔ w = true := by
  rw [h.value, e]

theorem defined_of {α : Type} {o : Outcome α} {v : α} {d : Prop} (h : Sum o v d) (hd : d) : o.defined :=
  h.defined.mpr hd

theorem decide_true_iff {p q : Prop} [Decidable q] (h : p ↔ q) : p ↔ decide q = true :=
  h.trans decide_eq_true_iff.symm

theorem inRange_zero (t : IntTy) : t.InRange 0 := by
  cases t <;> decide

theorem idx_inRange {t : IntTy} {xs : List Int} (h : ∀ x ∈ xs, t.InRange x) (i : Int) : t.InRange xs⟦i⟧ := by
  unfold idx
  rw [List.getD_eq_getElem?_getD]
  cases hx : xs[(i - 1).toNat]? with
  | none => exact inRange_zero t
  | some x => exact h x (List.mem_of_getElem? hx)

theorem forall_mem_idx {α : Type} [Inhabited α] {P : α → Prop} {xs : List α} (h : ∀ x ∈ xs, P x)
    (hd : P default) (i : Int) : P xs⟦i⟧ := by
  unfold idx
  rw [List.getD_eq_getElem?_getD]
  cases hx : xs[(i - 1).toNat]? with
  | none => exact hd
  | some x => exact h x (List.mem_of_getElem? hx)

theorem forall_mem_nil' {α : Type} (P : α → Prop) : ∀ x ∈ ([] : List α), P x :=
  fun _ h => absurd h List.not_mem_nil

theorem forall_mem_slice {α : Type} {P : α → Prop} {xs : List α} (h : ∀ x ∈ xs, P x) (a b : Int) :
    ∀ x ∈ Vjl.slice xs a b, P x :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem forall_mem_library_slice {α : Type} {P : α → Prop} {xs : List α} (h : ∀ x ∈ xs, P x) (a b : Int) :
    ∀ x ∈ Library.slice xs a b, P x :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem IsVecVec.forall_ok {α : Type} {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} {element : Logic.Ty} (H : IsVecVec h r refs enc ok xss element) :
    ∀ xs ∈ xss, ∀ x ∈ xs, ok x := by
  intro xs hxs x hx
  obtain ⟨k, hk, he⟩ := List.mem_iff_getElem.mp hxs
  have hv := (H.2.2.2 k hk).2.1
  have hg : xss.getD k [] = xs := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk, he]
    rfl
  rw [hg] at hv
  exact hv x hx

theorem mem_inRange {t : IntTy} {xs : List Int} (h : ∀ x ∈ xs, t.InRange x) {y : Int} (hy : y ∈ xs) :
    t.InRange y :=
  h y hy

theorem one_le_length_of_ne_nil {α : Type} {xs : List α} (h : ¬xs = []) : 1 ≤ (xs.length : Int) := by
  cases xs with
  | nil => exact absurd rfl h
  | cons _ t => simp only [List.length_cons]; lia

theorem one_le_pow_lit {b : Int} (hb : 1 ≤ b) : ∀ n : Nat, 1 ≤ b ^ n
  | 0 => by simp
  | n + 1 => by
    have h := one_le_pow_lit hb n
    have k := Int.mul_le_mul h hb (by decide) (Int.le_trans (by decide) h)
    rw [Int.pow_succ]
    simpa using k

theorem fdiv_facts (a : Int) {k : Int} (hk : 0 < k) : k * a.fdiv k ≤ a ∧ a < k * a.fdiv k + k := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (Int.le_of_lt hk)]
  have h1 := Int.emod_add_mul_ediv a k
  have h2 := Int.emod_nonneg a (Int.ne_of_gt hk)
  have h3 := Int.emod_lt_of_pos a hk
  constructor <;> lia

theorem fmod_facts (a : Int) {k : Int} (hk : 0 < k) : 0 ≤ a.fmod k ∧ a.fmod k < k := by
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hk)]
  exact ⟨Int.emod_nonneg a (Int.ne_of_gt hk), Int.emod_lt_of_pos a hk⟩

theorem tdiv_facts (a : Int) {k : Int} (hk : 0 < k) :
    k * a.tdiv k + a.tmod k = a ∧ (0 ≤ a → 0 ≤ a.tmod k ∧ a.tmod k < k) ∧ (a ≤ 0 → -k < a.tmod k ∧ a.tmod k ≤ 0) := by
  have h := Int.mul_tdiv_add_tmod a k
  have hb := tmod_bounds a k
  refine ⟨h, fun ha => ⟨hb.2.2.1 ha, (hb.1 hk).2⟩, fun ha => ⟨(hb.1 hk).1, hb.2.2.2 ha⟩⟩

theorem bit_bounds (x j : Int) : 0 ≤ Library.bit x j ∧ Library.bit x j ≤ 1 := by
  unfold Library.bit
  have h1 := Int.emod_nonneg (x >>> j.toNat) (by decide : (2 : Int) ≠ 0)
  have h2 := Int.emod_lt_of_pos (x >>> j.toNat) (by decide : (0 : Int) < 2)
  constructor <;> lia

theorem streamBit_bounds (d : List Int) (q : Int) : 0 ≤ Library.streamBit d q ∧ Library.streamBit d q ≤ 1 := by
  unfold Library.streamBit
  split
  · exact bit_bounds _ _
  · exact ⟨Int.le_refl 0, by decide⟩

theorem readBits_bounds (d : List Int) (p : Int) (n : Nat) : 0 ≤ Library.readBits d p n ∧ Library.readBits d p n < 2 ^ n := by
  induction n generalizing p with
  | zero => simp [Library.readBits]
  | succ n ih =>
    have h := ih (p + 1)
    have hb := streamBit_bounds d p
    rw [Library.readBits, Int.pow_succ]
    constructor <;> lia

theorem lsbBits_bounds (d : List Int) (p n : Int) : 0 ≤ Library.lsbBits d p n ∧ Library.lsbBits d p n < 2 ^ n.toNat :=
  readBits_bounds d p n.toNat

theorem two_pow_pos' (k : Nat) : (0 : Int) < 2 ^ k := by
  have h := Nat.two_pow_pos k
  exact_mod_cast h

theorem streamBitMsb_bounds (d : List Int) (q : Int) :
    0 ≤ Library.streamBitMsb d q ∧ Library.streamBitMsb d q ≤ 1 := by
  unfold Library.streamBitMsb
  split
  · exact bit_bounds _ _
  · exact ⟨Int.le_refl 0, by decide⟩

theorem readBitsMsb_bounds (d : List Int) (p : Int) (n : Nat) :
    0 ≤ Library.readBitsMsb d p n ∧ Library.readBitsMsb d p n < 2 ^ n := by
  induction n generalizing p with
  | zero => simp [Library.readBitsMsb]
  | succ n ih =>
    have h := ih (p + 1)
    have hp := two_pow_pos' n
    have hs : (2 : Int) ^ (n + 1) = 2 ^ n * 2 := Int.pow_succ 2 n
    have hc : Library.streamBitMsb d p = 0 ∨ Library.streamBitMsb d p = 1 := by
      have := streamBitMsb_bounds d p
      lia
    rw [Library.readBitsMsb, hs]
    rcases hc with hc | hc <;> rw [hc] <;> constructor <;> lia

theorem msbBits_bounds (d : List Int) (p n : Int) :
    0 ≤ Library.msbBits d p n ∧ Library.msbBits d p n < 2 ^ n.toNat :=
  readBitsMsb_bounds d p n.toNat

theorem bits_bounds (x lo n : Int) : 0 ≤ Library.bits x lo n ∧ Library.bits x lo n < 2 ^ n.toNat := by
  have h := two_pow_pos' n.toNat
  exact ⟨Int.emod_nonneg _ (Int.ne_of_gt h), Int.emod_lt_of_pos _ h⟩

theorem reverseBitsNat_bounds : ∀ (n : Nat) (x : Int),
    0 ≤ Library.reverseBitsNat x n ∧ Library.reverseBitsNat x n < 2 ^ n
  | 0, _ => by simp [Library.reverseBitsNat]
  | n + 1, x => by
    have ih := reverseBitsNat_bounds n (x >>> 1)
    have hb := bit_bounds x 0
    have hp := two_pow_pos' n
    have hs : (2 : Int) ^ (n + 1) = 2 ^ n * 2 := Int.pow_succ 2 n
    simp only [Library.reverseBitsNat]
    rw [hs]
    have hc : Library.bit x 0 = 0 ∨ Library.bit x 0 = 1 := by lia
    rcases hc with hc | hc <;> rw [hc] <;> constructor <;> lia

theorem reverseBits_bounds (x n : Int) :
    0 ≤ Library.reverseBits x n ∧ Library.reverseBits x n < 2 ^ n.toNat :=
  reverseBitsNat_bounds n.toNat x

theorem popcount_nonneg (x : Int) : 0 ≤ Library.popcount x := by
  unfold Library.popcount
  lia

theorem wrap_and_facts (t : IntTy) (a c : Int) (h0 : 0 ≤ c) (h1 : c ≤ t.max) :
    0 ≤ t.wrap (BitOp.apply t .and a c) ∧ t.wrap (BitOp.apply t .and a c) ≤ c :=
  BitOp.wrap_and_range t a c h0 h1

theorem wrap_and_facts_left (t : IntTy) (c a : Int) (h0 : 0 ≤ c) (h1 : c ≤ t.max) :
    0 ≤ t.wrap (BitOp.apply t .and c a) ∧ t.wrap (BitOp.apply t .and c a) ≤ c := by
  have h : BitOp.apply t .and c a = BitOp.apply t .and a c := by
    simp only [BitOp.apply]
    rw [Nat.and_comm]
  rw [h]
  exact BitOp.wrap_and_range t a c h0 h1

end Vjl.Contract.Eval
