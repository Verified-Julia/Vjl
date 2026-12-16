/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Tabulate
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Rewrite
import Lean.Meta.Tactic.Replace

namespace Vjl

variable {element : Logic.Ty}

theorem IsVec.lookup {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H : IsVec h r enc ok xs element) : h[r]? = some (.vec (xs.map enc) element) := H.1

theorem IsVec.lt {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H : IsVec h r enc ok xs element) : r < h.length := by
  have := H.1
  exact (List.getElem?_eq_some_iff.mp this).1

theorem IsVec.elems {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H : IsVec h r enc ok xs element) : ∀ x ∈ xs, ok x := H.2.1

theorem IsVec.length {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H : IsVec h r enc ok xs element) : IntTy.i64.InRange xs.length := H.2.2

theorem IsMut.valid {h : Heap} {r tag : Nat} {f : Fields α} {x : α} (H : IsMut h r tag f x) :
    f.ok x := H.2

theorem IsVecVec.lookup {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) :
    h[r]? = some (.vec (refs.map Value.ref) (.vectorRef element)) := H.1

theorem IsVecVec.lt {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) : r < h.length :=
  (List.getElem?_eq_some_iff.mp H.1).1

theorem IsVecVec.length {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value}
    {ok : α → Prop} {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) :
    IntTy.i64.InRange xss.length := H.2.2.1

theorem IsMut.lookup {h : Heap} {r tag : Nat} {f : Fields α} {x : α} (H : IsMut h r tag f x) :
    h[r]? = some (.mut tag (f.encs x)) := H.1

theorem IsMut.lt {h : Heap} {r tag : Nat} {f : Fields α} {x : α} (H : IsMut h r tag f x) :
    r < h.length := (List.getElem?_eq_some_iff.mp H.1).1

theorem Frame.refl (h : Heap) (mods : List Nat) : Frame h h mods := ⟨Nat.le_refl _, fun _ _ _ => rfl⟩

theorem Frame.trans {h h' h'' : Heap} {mods mods' : List Nat} (H₁ : Frame h h' mods)
    (H₂ : Frame h' h'' mods') (hsub : ∀ r ∈ mods', r ∈ mods ∨ h.length ≤ r) :
    Frame h h'' mods := by
  refine ⟨Nat.le_trans H₁.1 H₂.1, ?_⟩
  intro r hr hm
  have hm' : r ∉ mods' := by
    intro hin
    rcases hsub r hin with h1 | h1
    · exact hm h1
    · exact absurd hr (Nat.not_lt.mpr h1)
  rw [H₂.2 r (Nat.lt_of_lt_of_le hr H₁.1) hm']
  exact H₁.2 r hr hm

theorem Frame.trans_pure {h h' h'' : Heap} {mods : List Nat} (H₁ : Frame h h' mods)
    (H₂ : Frame h' h'' []) : Frame h h'' mods :=
  H₁.trans H₂ (fun _ hr => absurd hr (List.not_mem_nil))

theorem Frame.push {h h' : Heap} {mods : List Nat} (H : Frame h h' mods) (o : Obj) :
    Frame h (h' ++ [o]) mods := by
  refine ⟨by simp only [List.length_append, List.length_cons, List.length_nil]; exact Nat.le_add_right_of_le H.1, ?_⟩
  intro r hr hm
  rw [List.getElem?_append_left (Nat.lt_of_lt_of_le hr H.1)]
  exact H.2 r hr hm

theorem Frame.set {h h' : Heap} {mods : List Nat} (H : Frame h h' mods) (r : Nat) (o : Obj)
    (hr : r ∈ mods ∨ h.length ≤ r) : Frame h (h'.set r o) mods := by
  refine ⟨by simp only [List.length_set]; exact H.1, ?_⟩
  intro r' hr' hm
  have hne : r ≠ r' := by
    rcases hr with hr | hr
    · intro e; exact hm (e ▸ hr)
    · intro e; exact absurd (e ▸ hr') (Nat.not_lt.mpr hr)
  rw [List.getElem?_set_ne hne]
  exact H.2 r' hr' hm

theorem IsVecVec.inner {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) {i : Int} (h1 : 1 ≤ i)
    (h2 : i ≤ xss.length) : IsVec h refs⟦i⟧ enc ok xss⟦i⟧ element := by
  have := H.2.2.2 (i - 1).toNat (by lia)
  exact this

theorem IsVec.ne_of_isMut {α β : Type} {h : Heap} {r k tag : Nat} {enc : α → Value} {ok : α → Prop}
    {xs : List α} {f : Fields β} {x : β} (hv : IsVec h r enc ok xs element) (hm : IsMut h k tag f x) : r ≠ k := by
  intro e
  subst e
  have h1 := hv.1
  rw [hm.1] at h1
  cases h1

theorem IsVec.ne_of_mut {α : Type} {h : Heap} {r k tag : Nat} {enc : α → Value} {ok : α → Prop}
    {xs : List α} {ws : List Value} (hv : IsVec h r enc ok xs element) (hm : h[k]? = some (.mut tag ws)) : r ≠ k := by
  intro e
  subst e
  have h1 := hv.1
  rw [hm] at h1
  cases h1

theorem vget_map [Inhabited α] (f : α → Value) (xs : List α) (i : Int) (hf : ∀ x, f x ≠ .sym 0) :
    vget (xs.map f) i = if 1 ≤ i ∧ i ≤ xs.length then some (f xs⟦i⟧) else none := by
  unfold vget idx
  simp only [List.length_map, List.getElem?_map]
  split
  · rename_i hc
    have hlt : (i - 1).toNat < xs.length := by lia
    rw [List.getElem?_eq_getElem hlt, List.getD, List.getElem?_eq_getElem hlt]
    show assigned (some (f xs[(i - 1).toNat])) = _
    have := hf xs[(i - 1).toNat]
    unfold assigned
    split
    · rename_i e; exact absurd (Option.some.inj e) this
    · rfl
  · rfl

theorem forall_mem_set {xs : List α} {P : α → Prop} (H : ∀ x ∈ xs, P x) {a : α} (ha : P a)
    (k : Nat) : ∀ x ∈ xs.set k a, P x := by
  intro x hx
  rcases List.mem_or_eq_of_mem_set hx with h | h
  · exact H x h
  · exact h ▸ ha

theorem IntTy.wrap_zero (t : IntTy) : t.wrap 0 = 0 := by cases t <;> decide

theorem IntTy.wrap_eq_self {t : IntTy} {x : Int} (h : t.InRange x) : t.wrap x = x := by
  unfold IntTy.wrap
  have hb : (2 : Int) ^ t.bits = t.max - t.min + 1 := by cases t <;> decide
  rw [hb, Int.emod_eq_of_lt (by have := h.1; lia) (by have := h.2; lia)]
  lia

theorem sum_nonneg {xs : List Int} (h : ∀ x ∈ xs, 0 ≤ x) : 0 ≤ xs.sum := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.sum_cons]
    have := h x (List.mem_cons_self ..)
    have := ih fun y hy => h y (List.mem_cons_of_mem _ hy)
    lia

theorem IntTy.wrap_sum_unsigned {t : IntTy} {xs : List Int} (h : ∀ x ∈ xs, t.InRange x)
    (unsigned : t.signed = false) (fits : xs.sum ≤ t.max) : t.wrap xs.sum = xs.sum := by
  have zero : t.min = 0 := by simp [IntTy.min, unsigned]
  refine IntTy.wrap_eq_self ⟨?_, fits⟩
  rw [zero]
  exact sum_nonneg fun x hx => zero ▸ (h x hx).1

theorem IntTy.wrap_inRange (t : IntTy) (x : Int) : t.InRange (t.wrap x) := by
  unfold IntTy.wrap IntTy.InRange
  have hb : (2 : Int) ^ t.bits = t.max - t.min + 1 := by cases t <;> decide
  have hpos : (0 : Int) < t.max - t.min + 1 := by cases t <;> decide
  rw [hb]
  have h1 := Int.emod_nonneg (x - t.min) (Int.ne_of_gt hpos)
  have h2 := Int.emod_lt_of_pos (x - t.min) hpos
  lia

theorem prod_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := Int.mul_nonneg ha hb

theorem prod_le {a b A B : Int} (ha : 0 ≤ a) (hb : 0 ≤ b) (hA : a ≤ A) (hB : b ≤ B) :
    a * b ≤ A * B := Int.mul_le_mul hA hB hb (Int.le_trans ha hA)

theorem prod_ge_left {a b c : Int} (hc : c ≤ a) (hb : 0 ≤ b) : c * b ≤ a * b :=
  Int.mul_le_mul_of_nonneg_right hc hb

theorem prod_ge_right {a b c : Int} (hc : c ≤ b) (ha : 0 ≤ a) : a * c ≤ a * b :=
  Int.mul_le_mul_of_nonneg_left hc ha

theorem tdiv_facts {x b : Int} (hx : 0 ≤ x) (hb : 0 < b) :
    0 ≤ x.tdiv b ∧ 0 ≤ x.tmod b ∧ x.tmod b < b ∧ x = b * x.tdiv b + x.tmod b := by
  rw [Int.tdiv_eq_ediv_of_nonneg hx, Int.tmod_eq_emod_of_nonneg hx]
  exact ⟨Int.ediv_nonneg hx (Int.le_of_lt hb), Int.emod_nonneg x (Int.ne_of_gt hb),
    Int.emod_lt_of_pos x hb, (Int.mul_ediv_add_emod x b).symm⟩

theorem LibSpec.wp {p : Library} {s : FnSpec} (H : LibSpec p s) (o : Oracle) {vs : List Value} {h : Heap}
    {W : Value → Heap → Prop} (hpre : s.pre vs h)
    (hk : ∀ v h', s.post vs h v h' → W v h') : ∃ v h', p o vs h = .ok v h' ∧ W v h' := by
  obtain ⟨v, h', e, hpost⟩ := H o vs h hpre
  exact ⟨v, h', e, hk v h' hpost⟩

theorem IsVec.frame {h h' : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    {mods : List Nat} (H : IsVec h r enc ok xs element) (F : Frame h h' mods) (hr : r ∉ mods) :
    IsVec h' r enc ok xs element := by
  refine ⟨?_, H.2⟩
  rw [F.2 r H.lt hr]
  exact H.1

theorem IsMut.frame {h h' : Heap} {r tag : Nat} {f : Fields α} {x : α} {mods : List Nat}
    (H : IsMut h r tag f x) (F : Frame h h' mods) (hr : r ∉ mods) : IsMut h' r tag f x := by
  refine ⟨?_, H.2⟩
  rw [F.2 r H.lt hr]
  exact H.1

theorem idx_set {α : Type} [Inhabited α] (l : List α) (n : Nat) (x : α) (k : Int) :
    (l.set n x)⟦k⟧ = if (k - 1).toNat = n then (if n < l.length then x else l⟦k⟧) else l⟦k⟧ := by
  unfold idx
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set]
  split <;> split <;> simp_all

theorem IntTy.wrap_bounds (t : IntTy) (x : Int) : t.min ≤ t.wrap x ∧ t.wrap x ≤ t.max :=
  IntTy.wrap_inRange t x

section Nested

variable {α : Type}

theorem IsVec.set_ne {h : Heap} {q r : Nat} {enc : α → Value} {ok : α → Prop} {ys : List α} {o : Obj}
    (H : IsVec h q enc ok ys element) (hne : q ≠ r) : IsVec (h.set r o) q enc ok ys element := by
  refine ⟨?_, H.2⟩
  rw [List.getElem?_set_ne (Ne.symm hne)]
  exact H.1

theorem IsVec.append {h : Heap} {q : Nat} {enc : α → Value} {ok : α → Prop} {ys : List α} (o : Obj)
    (H : IsVec h q enc ok ys element) : IsVec (h ++ [o]) q enc ok ys element := by
  refine ⟨?_, H.2⟩
  rw [List.getElem?_append_left H.lt]
  exact H.1

theorem IsVec.ne_outer {h : Heap} {r q : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} {ys : List α}
    (H : IsVecVec h r refs enc ok xss element) (Hq : IsVec h q enc ok ys element) : q ≠ r := by
  rintro rfl
  have same := (Obj.vec.inj (Option.some.inj (Hq.1.symm.trans H.1))).2
  have size := congrArg sizeOf same
  simp only [Logic.Ty.vectorRef, Logic.Ty.tagged.sizeOf_spec, Logic.Ty.vec.sizeOf_spec, Logic.Ty.raw.sizeOf_spec] at size
  lia

theorem IsVecVec.inner_at {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) {m : Nat} (hm : m < refs.length) :
    IsVec h (refs.getD m 0) enc ok (xss.getD m []) element := H.2.2.2 m (by rw [← H.2.1]; exact hm)

theorem IsVecVec.set_outer {h : Heap} {r q k : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} {ys : List α}
    (H : IsVecVec h r refs enc ok xss element) (Hq : IsVec h q enc ok ys element) (hk : k < refs.length) :
    IsVecVec (h.set r (.vec ((refs.set k q).map Value.ref) (.vectorRef element))) r (refs.set k q) enc ok (xss.set k ys) element := by
  have hr : r < h.length := H.lt
  have hlen := H.2.1
  refine ⟨by simp [List.getElem?_set_self hr], by simp [hlen], by simpa [List.length_set] using H.2.2.1, ?_⟩
  intro m hm
  simp only [List.length_set] at hm
  by_cases hmk : m = k
  · subst hmk
    have e1 : (refs.set m q).getD m 0 = q := by simp [List.getD_eq_getElem?_getD, hk]
    have e2 : (xss.set m ys).getD m [] = ys := by simp [List.getD_eq_getElem?_getD, hm]
    rw [e1, e2]
    exact Hq.set_ne (IsVec.ne_outer H Hq)
  · have e1 : (refs.set k q).getD m 0 = refs.getD m 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk)]
    have e2 : (xss.set k ys).getD m [] = xss.getD m [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm hmk)]
    rw [e1, e2]
    have Hm := H.inner_at (m := m) (by lia)
    exact Hm.set_ne (IsVec.ne_outer H Hm)

theorem IsVecVec.push_outer {h : Heap} {r q : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} {ys : List α}
    (H : IsVecVec h r refs enc ok xss element) (Hq : IsVec h q enc ok ys element)
    (hlen : IntTy.i64.InRange ((xss.length : Int) + 1)) :
    IsVecVec (h.set r (.vec ((refs ++ [q]).map Value.ref) (.vectorRef element))) r (refs ++ [q]) enc ok (xss ++ [ys]) element := by
  have hr : r < h.length := H.lt
  have hl := H.2.1
  refine ⟨by simp [List.getElem?_set_self hr], by simp [hl], by simpa using hlen, ?_⟩
  intro m hm
  simp only [List.length_append, List.length_singleton] at hm
  by_cases hmk : m = refs.length
  · have e1 : (refs ++ [q]).getD m 0 = q := by simp [List.getD_eq_getElem?_getD, hmk]
    have e2 : (xss ++ [ys]).getD m [] = ys := by simp [List.getD_eq_getElem?_getD, hmk, hl]
    rw [e1, e2]
    exact Hq.set_ne (IsVec.ne_outer H Hq)
  · have hm' : m < refs.length := by lia
    have e1 : (refs ++ [q]).getD m 0 = refs.getD m 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left hm']
    have e2 : (xss ++ [ys]).getD m [] = xss.getD m [] := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_append_left (show m < xss.length by lia)]
    rw [e1, e2]
    have Hm := H.inner_at hm'
    exact Hm.set_ne (IsVec.ne_outer H Hm)

theorem IsVecVec.empty {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop}
    (H : h[r]? = some (.vec [] (.vectorRef element))) : IsVecVec h r [] enc ok [] element :=
  ⟨by simpa using H, rfl, by simp [IntTy.InRange, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed], fun m hm => absurd hm (by simp)⟩

theorem IsVecVec.set_ne {h : Heap} {r r' : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} {o : Obj} (H : IsVecVec h r refs enc ok xss element) (hne : r ≠ r')
    (hrefs : ∀ m, m < refs.length → refs.getD m 0 ≠ r') : IsVecVec (h.set r' o) r refs enc ok xss element := by
  refine ⟨by rw [List.getElem?_set_ne (Ne.symm hne)]; exact H.1, H.2.1, H.2.2.1, ?_⟩
  intro m hm
  exact (H.2.2.2 m hm).set_ne (hrefs m (by rw [H.2.1]; exact hm))

theorem IsVecVec.append {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} (o : Obj) (H : IsVecVec h r refs enc ok xss element) :
    IsVecVec (h ++ [o]) r refs enc ok xss element := by
  refine ⟨by rw [List.getElem?_append_left H.lt]; exact H.1, H.2.1, H.2.2.1, ?_⟩
  intro m hm
  exact (H.2.2.2 m hm).append o

theorem IsVecVec.frame {h h' : Heap} {r : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} {mods : List Nat} (H : IsVecVec h r refs enc ok xss element) (F : Frame h h' mods)
    (hr : r ∉ mods) (hrefs : ∀ m, m < refs.length → refs.getD m 0 ∉ mods) :
    IsVecVec h' r refs enc ok xss element := by
  refine ⟨by rw [F.2 r H.lt hr]; exact H.1, H.2.1, H.2.2.1, ?_⟩
  intro m hm
  exact (H.2.2.2 m hm).frame F (hrefs m (by rw [H.2.1]; exact hm))

theorem IsVecVec.frame_nil {h h' : Heap} {r : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) (F : Frame h h' []) :
    IsVecVec h' r refs enc ok xss element :=
  H.frame F (List.not_mem_nil) (fun _ _ => List.not_mem_nil)

end Nested

namespace Measure

theorem lt_of_lt_after (common : Measure) {a b : Nat} {left right : Measure}
    (smaller : a < b) (fits : (common ++ a :: left).length ≤ maxLength := by simp [Vjl.Measure.maxLength]) :
    Lt (common ++ a :: left) (common ++ b :: right) := by
  refine ⟨fits, ?_⟩
  clear fits
  induction common with
  | nil => exact Or.inl smaller
  | cons _ _ ih => exact Or.inr ⟨rfl, ih⟩

end Measure

end Vjl

namespace Vjl

theorem IsVec.set_self {h : Heap} {r k : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α} {y : α}
    (H : IsVec h r enc ok xs element) (hy : ok y) :
    IsVec (h.set r (.vec ((xs.set k y).map enc) element)) r enc ok (xs.set k y) element := by
  refine ⟨?_, fun x hx => forall_mem_set H.2.1 hy k x hx, by simpa using H.2.2⟩
  rw [List.getElem?_set_self H.lt]

theorem IsVec.push_self {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α} {y : α}
    (H : IsVec h r enc ok xs element) (hy : ok y) (hl : IntTy.i64.InRange (xs.length + 1 : Nat)) :
    IsVec (h.set r (.vec ((xs ++ [y]).map enc) element)) r enc ok (xs ++ [y]) element := by
  refine ⟨?_, fun x hx => ?_, by simpa using hl⟩
  · rw [List.getElem?_set_self H.lt]
  · rcases List.mem_append.mp hx with hx | hx
    · exact H.2.1 x hx
    · rw [List.mem_singleton.mp hx]; exact hy

theorem IsVec.slice {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H : IsVec h r enc ok xs element) (a b : Int) :
    IsVec (h ++ [.vec (((xs.map enc).drop (a - 1).toNat).take (b - a + 1).toNat) element]) h.length enc ok
      (Vjl.slice xs a b) element := by
  have h1 : (Vjl.slice xs a b).length ≤ xs.length := by
    simp only [Vjl.slice, List.length_take, List.length_drop]; lia
  refine ⟨by simp [Vjl.slice, List.map_drop, List.map_take],
    fun x hx => H.2.1 x (List.mem_of_mem_drop (List.mem_of_mem_take hx)), ?_⟩
  have h2 := H.2.2
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at h2 ⊢
  lia

theorem IsVec.copy {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H : IsVec h r enc ok xs element) : IsVec (h ++ [.vec (xs.map enc) element]) h.length enc ok xs element :=
  ⟨by simp, H.2.1, H.2.2⟩

end Vjl

namespace Vjl

variable {α : Type}

theorem Frame.mono {h h' : Heap} {mods : List Nat} (F : Frame h h' []) : Frame h h' mods :=
  ⟨F.1, fun r hr _ => F.2 r hr List.not_mem_nil⟩

theorem Frame.fresh {h₀ h h' : Heap} {r : Nat} (F₀ : Frame h₀ h []) (F : Frame h h' [r]) (hr : h₀.length ≤ r) :
    Frame h₀ h' [] := F₀.trans F (fun q hq => Or.inr (by rw [List.mem_singleton.mp hq]; exact hr))

theorem IsVecVec.new {h : Heap} {enc : α → Value} {ok : α → Prop} :
    IsVecVec (h ++ [.vec [] (.vectorRef element)]) h.length [] enc ok [] element :=
  IsVecVec.empty (by rw [List.getElem?_append_right (Nat.le_refl _)]; simp)

theorem IsVec.new {h : Heap} {enc : α → Value} {ok : α → Prop} : IsVec (h ++ [.vec [] element]) h.length enc ok [] element :=
  ⟨by simp, by simp, (IsVecVec.new (element := element) (h := h) (enc := enc) (ok := ok)).2.2.1⟩

theorem IsVec.keep {h₀ h : Heap} {r q : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H₀ : IsVec h₀ r enc ok xs element) (H : IsVec h r enc ok xs element) (hq : h₀.length ≤ q) (o : Obj) :
    IsVec (h.set q o) r enc ok xs element := H.set_ne (r := q) (o := o) (by have := H₀.lt; lia)

theorem IsVecVec.keep {h₀ h : Heap} {r q : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} (H₀ : IsVecVec h₀ r refs enc ok xss element) (H : IsVecVec h r refs enc ok xss element)
    (hq : h₀.length ≤ q) (o : Obj) : IsVecVec (h.set q o) r refs enc ok xss element := by
  refine H.set_ne (r' := q) (o := o) (by have := H₀.lt; lia) (fun m hm => ?_)
  have := (H₀.inner_at hm).lt
  lia

theorem IsVec.fresh {h₀ h h' : Heap} {r q : Nat} {enc : α → Value} {ok : α → Prop} {xs : List α}
    (H₀ : IsVec h₀ r enc ok xs element) (H : IsVec h r enc ok xs element) (F : Frame h h' [q]) (hq : h₀.length ≤ q) :
    IsVec h' r enc ok xs element := H.frame F (fun e => by have := H₀.lt; rw [List.mem_singleton.mp e] at this; lia)

theorem IsVecVec.fresh {h₀ h h' : Heap} {r q : Nat} {refs : List Nat} {enc : α → Value} {ok : α → Prop}
    {xss : List (List α)} (H₀ : IsVecVec h₀ r refs enc ok xss element) (H : IsVecVec h r refs enc ok xss element)
    (F : Frame h h' [q]) (hq : h₀.length ≤ q) : IsVecVec h' r refs enc ok xss element := by
  refine H.frame F (fun e => ?_) (fun m hm e => ?_)
  · have := H₀.lt; rw [List.mem_singleton.mp e] at this; lia
  · have := (H₀.inner_at hm).lt; rw [List.mem_singleton.mp e] at this; lia

theorem toNat_mul_self {n : Int} (hn : 0 ≤ n) : (n * n).toNat = n.toNat * n.toNat := by
  have h1 : ((n * n).toNat : Int) = n * n := Int.toNat_of_nonneg (Int.mul_nonneg hn hn)
  have h2 : ((n.toNat * n.toNat : Nat) : Int) = n * n := by
    rw [Int.natCast_mul, Int.toNat_of_nonneg hn]
  exact Int.ofNat.inj (h1.trans h2.symm)

theorem row_end_le {n i : Int} (h0 : 0 ≤ i) (h1 : i < n) : i * n + n ≤ n * n := by
  have : (i + 1) * n ≤ n * n := Int.mul_le_mul_of_nonneg_right (by lia) (by lia)
  rw [Int.add_mul] at this; lia

theorem emod_facts (a b : Int) (h : b ≠ 0) : 0 ≤ a % b ∧ a % b < (if b < 0 then -b else b) ∧ (a % b = 0 ↔ b ∣ a) := by
  refine ⟨Int.emod_nonneg a h, ?_, (Int.dvd_iff_emod_eq_zero).symm⟩
  split
  · rw [← Int.emod_neg]; exact Int.emod_lt_of_pos a (by lia)
  · exact Int.emod_lt_of_pos a (by lia)

theorem fmod_bounds (a b : Int) :
    (0 < b → 0 ≤ a.fmod b ∧ a.fmod b < b) ∧ (b < 0 → b < a.fmod b ∧ a.fmod b ≤ 0) := by
  rw [Int.fmod_eq_emod]
  constructor
  · intro hb
    have := emod_facts a b (by lia)
    split <;> split at this <;> lia
  · intro hb
    have := emod_facts a b (by lia)
    split <;> split at this <;> grind

theorem tmod_bounds (a b : Int) :
    (0 < b → -b < a.tmod b ∧ a.tmod b < b) ∧ (b < 0 → b < a.tmod b ∧ a.tmod b < -b) ∧
      (0 ≤ a → 0 ≤ a.tmod b) ∧ (a ≤ 0 → a.tmod b ≤ 0) := by
  by_cases h : b = 0
  · subst h; simp [Int.tmod_zero]
  rw [Int.tmod_eq_emod]
  have := emod_facts a b h
  have hn : ((b.natAbs : Nat) : Int) = (if b < 0 then -b else b) := by split <;> lia
  split
  · rename_i hc; simp only [Int.natCast_zero, Int.sub_zero]
    have h0 : a = 0 → b ∣ a := fun e => e ▸ Int.dvd_zero b
    split at this <;> grind
  · rename_i hc; rw [hn]
    have : a % b ≠ 0 := fun e => hc (Or.inr (this.2.2.mp e))
    split at * <;> grind

theorem tdiv_bounds (a b : Int) : 0 ≤ a → 2 ≤ b → 0 ≤ a.tdiv b ∧ (0 < a → a.tdiv b < a) := by
  intro ha hb
  rw [Int.tdiv_eq_ediv_of_nonneg ha]
  refine ⟨Int.ediv_nonneg ha (by lia), fun h => Int.ediv_lt_of_lt_mul (by lia) ?_⟩
  have : a * 1 < a * b := Int.mul_lt_mul_of_pos_left (by lia) h
  lia

theorem fdiv_bounds (a b : Int) : 0 ≤ a → 2 ≤ b → 0 ≤ a.fdiv b ∧ (0 < a → a.fdiv b < a) := by
  intro ha hb
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by lia)]
  refine ⟨Int.ediv_nonneg ha (by lia), fun h => Int.ediv_lt_of_lt_mul (by lia) ?_⟩
  have : a * 1 < a * b := Int.mul_lt_mul_of_pos_left (by lia) h
  lia

end Vjl

namespace Vjl.Division

open Lean Meta Elab Tactic

def bounds : List (Name × Name) :=
  [(``Int.fmod, ``Vjl.fmod_bounds), (``Int.tmod, ``Vjl.tmod_bounds),
   (``Int.tdiv, ``Vjl.tdiv_bounds), (``Int.fdiv, ``Vjl.fdiv_bounds)]

partial def terms (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := if !e.hasLooseBVars && bounds.any (fun b => e.isAppOfArity b.1 2) && !acc.contains e
    then acc.push e else acc
  match e with
  | .app f a => terms a (terms f acc)
  | .lam _ t b _ | .forallE _ t b _ => terms b (terms t acc)
  | .letE _ t v b _ => terms b (terms v (terms t acc))
  | .mdata _ b | .proj _ _ b => terms b acc
  | _ => acc

elab "vjl_division_facts" : tactic => withMainContext do
  let goal ← getMainGoal
  let mut found := terms (← instantiateMVars (← goal.getType)) #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      found := terms (← instantiateMVars d.type) found
  let facts ← found.filterMapM fun t => do
    let some (_, lemma) := bounds.find? (fun b => t.isAppOfArity b.1 2) | return none
    let proof := mkApp2 (mkConst lemma) (t.getArg! 0) (t.getArg! 1)
    return some { userName := `division, type := ← inferType proof, value := proof : Hypothesis }
  let (_, goal) ← goal.assertHypotheses facts
  replaceMainGoal [goal]

end Vjl.Division

namespace Vjl.Unwrap

open Lean Meta Elab Tactic

partial def wraps (e : Expr) (acc : Array Expr) : Array Expr :=
  let acc := match e with
    | .app f a => wraps a (wraps f acc)
    | .lam _ t b _ | .forallE _ t b _ => wraps b (wraps t acc)
    | .letE _ t v b _ => wraps b (wraps v (wraps t acc))
    | .mdata _ b | .proj _ _ b => wraps b acc
    | _ => acc
  if !e.hasLooseBVars && e.isAppOfArity ``IntTy.wrap 2 && !acc.contains e then acc.push e else acc

def inRange (t x : Expr) : TacticM (Option Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``IntTy.InRange) t x)
  let s ← saveState
  let msgs ← Core.getMessageLog
  let ok ← tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := 4000 * 1000 }) <| Core.withCurrHeartbeats do
      let gs ← Term.TermElabM.run' (Term.withoutErrToSorry (Tactic.run m.mvarId! (evalTactic (← `(tactic|
        ((try simp only [Vjl.IntTy.InRange, Vjl.IntTy.min, Vjl.IntTy.max, Vjl.IntTy.bits, Vjl.IntTy.signed,
            reduceIte, Bool.false_eq_true, Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.reduceNeg,
            Int.reduceSub] at *) <;> lia))))))
      pure (gs.isEmpty && !(← instantiateMVars m).hasSorry))
    fun _ => pure false
  Core.setMessageLog msgs
  unless ok do
    s.restore
    return none
  return some (← instantiateMVars m)

def unwrapOnce (g : MVarId) (hyps : Bool) (failed : Array Expr) : TacticM (Option MVarId × Array Expr) :=
  g.withContext do
    let mut failed := failed
    let mut places : Array (Option FVarId × Expr) := #[(none, ← instantiateMVars (← g.getType))]
    if hyps then
      for d in ← getLCtx do
        unless d.isImplementationDetail || !(← isProp d.type) do
          places := places.push (some d.fvarId, ← instantiateMVars d.type)
    for (place, ty) in places do
      for w in wraps ty #[] do
        if failed.contains w then continue
        match ← inRange (w.getArg! 0) (w.getArg! 1) with
        | none => failed := failed.push w
        | some h =>
          let r ← g.rewrite ty (mkApp3 (mkConst ``IntTy.wrap_eq_self) (w.getArg! 0) (w.getArg! 1) h)
          match place with
          | none => return (some (← g.replaceTargetEq r.eNew r.eqProof), failed)
          | some f => return (some (← g.replaceLocalDecl f r.eNew r.eqProof).mvarId, failed)
    return (none, failed)

def unwrap (hyps : Bool) : TacticM Unit := do
  let mut goal ← getMainGoal
  let mut failed : Array Expr := #[]
  for _ in [:256] do
    let (next, failed') ← unwrapOnce goal hyps failed
    failed := failed'
    let some g := next | break
    goal := g
  replaceMainGoal [goal]
  evalTactic (← `(tactic| try with_reducible rfl))

elab "vjl_unwrap" : tactic => unwrap false

elab "vjl_unwrap" " at " "*" : tactic => unwrap true

end Vjl.Unwrap

namespace Vjl.WF

def guardAnd (a : Prop) (b : a → Prop) : Prop := ∃ h : a, b h

def guardOr (a : Prop) (b : ¬a → Prop) : Prop := a ∨ ∃ h : ¬a, b h

instance (a : Prop) (b : a → Prop) [Decidable a] [∀ h, Decidable (b h)] : Decidable (guardAnd a b) :=
  if h : a then decidable_of_iff (b h) ⟨fun y => ⟨h, y⟩, fun ⟨_, y⟩ => y⟩ else isFalse fun ⟨x, _⟩ => h x

instance (a : Prop) (b : ¬a → Prop) [Decidable a] [∀ h, Decidable (b h)] : Decidable (guardOr a b) :=
  if h : a then isTrue (Or.inl h)
  else decidable_of_iff (b h) ⟨fun y => Or.inr ⟨h, y⟩, fun g => g.elim (fun x => absurd x h) fun ⟨_, y⟩ => y⟩

@[wf_preprocess] theorem and_guard {a b : Prop} : (a ∧ b) = guardAnd a (fun _ => b) :=
  propext ⟨fun ⟨x, y⟩ => ⟨x, y⟩, fun ⟨x, y⟩ => ⟨x, y⟩⟩

@[wf_preprocess] theorem or_guard {a b : Prop} : (a ∨ b) = guardOr a (fun _ => b) :=
  propext ⟨fun g => (Classical.em a).elim Or.inl fun n => g.elim (fun x => absurd x n) fun y => Or.inr ⟨n, y⟩,
    fun g => g.elim Or.inl fun ⟨_, y⟩ => Or.inr y⟩

end Vjl.WF

syntax "vjl_decreasing" (ppSpace str)? : tactic

macro_rules
  | `(tactic| vjl_decreasing $[$label]?) => do
    let measure := match label with
      | some l => s!"the @decreases measure {l.getString}"
      | none => "the @decreases measure"
    let message := Lean.Syntax.mkStrLit s!"vjl_decreasing: {measure} does not provably decrease at this recursive call. \
      The call is reached on every input where the conditions before it are false or undefined, \
      so `cond ? stop : f(...)` with a `cond` that can be undefined also reaches it where `cond` is \
      undefined. Guard the call with a condition that implies the decrease, as in \
      `cond' ? f(...) : stop` or `cond' && f(...)`, or make the condition total."
    `(tactic|
      (all_goals (try simp_all only [Vjl.WF.guardAnd, Vjl.WF.guardOr, exists_prop, Vjl.length_slice, Vjl.length_irange, List.length_append,
         List.length_cons, List.length_nil])
       all_goals first
         | ((try simp only [Vjl.IntTy.min, Vjl.IntTy.max, Vjl.IntTy.bits, Vjl.IntTy.signed, reduceIte,
             Bool.false_eq_true, Nat.reducePow, Nat.reduceSub, Int.reducePow, Int.reduceNeg, Int.reduceSub] at *)
             <;> vjl_division_facts <;> lia)
         | fail $message))
