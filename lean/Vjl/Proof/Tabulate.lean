/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Index

namespace Vjl

abbrev Tabulates {α : Type} [Inhabited α] (a : List α) (lo hi : Int) (f : Int → α) : Prop :=
  ∀ t, lo ≤ t → t < hi → a⟦t + 1⟧ = f t

theorem tabulates_iff_nat {α : Type} [Inhabited α] {a : List α} {n : Int} {f : Int → α} :
    Tabulates a 0 n f ↔ ∀ t : Nat, (t : Int) < n → a⟦(t : Int) + 1⟧ = f t :=
  ⟨fun H t h => H t (by lia) h, fun H t h0 h1 => by
    have e := H t.toNat (by lia)
    rwa [Int.toNat_of_nonneg h0] at e⟩

theorem stride_emod {r s i : Int} (h0 : 0 ≤ r) (h1 : r < s) : (r + i * s) % s = r := by
  rw [Int.add_mul_emod_self_right, Int.emod_eq_of_lt h0 h1]

theorem stride_ediv {r s i : Int} (h0 : 0 ≤ r) (h1 : r < s) : (r + i * s) / s = i := by
  rw [Int.add_mul_ediv_right _ _ (by lia), Int.ediv_eq_zero_of_lt h0 h1, Int.zero_add]

namespace Tabulates

variable {α β : Type} [Inhabited α] [Inhabited β] {a b : List α} {lo hi : Int} {f g : Int → α}

theorem empty (a : List α) (f : Int → α) (h : hi ≤ lo) : Tabulates a lo hi f :=
  fun _ h1 h2 => absurd (Int.lt_of_lt_of_le h2 h) (Int.not_lt.mpr h1)

theorem mono (H : Tabulates a lo hi f) {lo' hi' : Int} (h1 : lo ≤ lo') (h2 : hi' ≤ hi) : Tabulates a lo' hi' f :=
  fun t ht1 ht2 => H t (by lia) (by lia)

theorem congr (H : Tabulates a lo hi f) (h : ∀ t, lo ≤ t → t < hi → f t = g t) : Tabulates a lo hi g :=
  fun t ht1 ht2 => (H t ht1 ht2).trans (h t ht1 ht2)

theorem union {mid : Int} (H₁ : Tabulates a lo mid f) (H₂ : Tabulates a mid hi f) : Tabulates a lo hi f :=
  fun t ht1 ht2 => if h : t < mid then H₁ t ht1 h else H₂ t (by lia) ht2

theorem succ (H : Tabulates a lo hi f) (h : a⟦hi + 1⟧ = f hi) : Tabulates a lo (hi + 1) f :=
  fun t ht1 ht2 => if e : t = hi then e ▸ h else H t ht1 (by lia)

theorem succ_iff (h : lo ≤ hi) : Tabulates a lo (hi + 1) f ↔ Tabulates a lo hi f ∧ a⟦hi + 1⟧ = f hi :=
  ⟨fun H => ⟨H.mono (Int.le_refl _) (by lia), H hi h (by lia)⟩, fun ⟨H, e⟩ => H.succ e⟩

theorem split_low (h : lo < hi) : Tabulates a lo hi f ↔ a⟦lo + 1⟧ = f lo ∧ Tabulates a (lo + 1) hi f :=
  ⟨fun H => ⟨H lo (Int.le_refl _) h, H.mono (by lia) (Int.le_refl _)⟩,
    fun ⟨e, H⟩ t ht1 ht2 => if h' : t = lo then h' ▸ e else H t (by lia) ht2⟩

theorem trans (H : Tabulates a lo hi (fun t => b⟦t + 1⟧)) (H' : Tabulates b lo hi f) : Tabulates a lo hi f :=
  fun t ht1 ht2 => (H t ht1 ht2).trans (H' t ht1 ht2)

theorem symm (H : Tabulates a lo hi (fun t => b⟦t + 1⟧)) : Tabulates b lo hi (fun t => a⟦t + 1⟧) :=
  fun t ht1 ht2 => (H t ht1 ht2).symm

theorem set (H : Tabulates a lo hi f) (hlo : 0 ≤ lo) (v : α) {i j : Int} (hij : i = j + 1) (h0 : 0 ≤ j)
    (hj : j < a.length) : Tabulates (a⟦i ↦ v⟧) lo hi (fun t => if t = j then v else f t) := by
  intro t ht1 ht2
  dsimp only
  rw [idx_iset (by lia) (by lia) (by lia)]
  by_cases e : t = j
  · rw [ite_eq_left (by lia), ite_eq_left e]
  · rw [ite_eq_right (by lia), ite_eq_right e]
    exact H t ht1 ht2

theorem set_outside (H : Tabulates a lo hi f) (hlo : 0 ≤ lo) (v : α) {i : Int} (h1 : 1 ≤ i)
    (hout : i ≤ lo ∨ hi < i) : Tabulates (a⟦i ↦ v⟧) lo hi f := by
  intro t ht1 ht2
  rw [idx_iset_ne h1 (by lia) (by lia)]
  exact H t ht1 ht2

theorem extend (H : Tabulates a lo hi f) (hlo : 0 ≤ lo) {i : Int} {v : α} (hi_eq : i = hi + 1)
    (hlen : i ≤ a.length) (hv : v = f hi) : Tabulates (a⟦i ↦ v⟧) lo i f := by
  intro t ht1 ht2
  rw [idx_iset (by lia) hlen (by lia)]
  by_cases e : t = hi
  · rw [ite_eq_left (by lia), hv, e]
  · rw [ite_eq_right (by lia)]
    exact H t ht1 (by lia)

theorem start (H : Tabulates a lo hi f) {j : Int} (h : j ≤ lo) (g : Int → α) :
    Tabulates a lo hi (fun t => if t < j then g t else f t) := by
  intro t ht1 ht2
  dsimp only
  rw [ite_eq_right (by lia)]
  exact H t ht1 ht2

theorem stride {j : Int} (H : Tabulates a lo hi (fun t => if t < j then g t else f t)) (hlo : 0 ≤ lo)
    {i s : Int} {v : α} (hij : i = j + 1) (hs : 0 < s) (h0 : 0 ≤ j) (hj : j < a.length) (hv : v = g j)
    (same : ∀ t, j < t → t < j + s → g t = f t) :
    Tabulates (a⟦i ↦ v⟧) lo hi (fun t => if t < j + s then g t else f t) := by
  intro t ht1 ht2
  have e1 := H t ht1 ht2
  dsimp only at e1 ⊢
  rw [idx_iset (by lia) (by lia) (by lia)]
  by_cases e : t = j
  · rw [ite_eq_left (by lia), ite_eq_left (by lia), hv, e]
  · rw [ite_eq_right (by lia), e1]
    by_cases h1 : t < j
    · rw [ite_eq_left h1, ite_eq_left (by lia)]
    · rw [ite_eq_right h1]
      by_cases h2 : t < j + s
      · rw [ite_eq_left h2, same t (by lia) h2]
      · rw [ite_eq_right h2]

theorem fill {j : Int} (H : Tabulates a lo hi (fun t => if t < j then g t else f t)) (hlo : 0 ≤ lo) {i : Int}
    {v : α} (hij : i = j + 1) (h0 : 0 ≤ j) (hj : j < a.length) (hv : v = g j) :
    Tabulates (a⟦i ↦ v⟧) lo hi (fun t => if t < j + 1 then g t else f t) :=
  H.stride hlo hij (by lia) h0 hj hv fun _ h1 h2 => absurd h2 (by lia)

theorem finish {j : Int} (H : Tabulates a lo hi (fun t => if t < j then g t else f t)) (h : hi ≤ j) :
    Tabulates a lo hi g :=
  H.congr fun _ _ ht => ite_eq_left (by lia)

theorem start_mod (H : Tabulates a lo hi f) {j s r : Int} (hlo : 0 ≤ lo) (hj : j ≤ r) (hr : r < s)
    (g : Int → α) : Tabulates a lo hi (fun t => if t % s = r ∧ t < j then g t else f t) := by
  intro t ht1 ht2
  dsimp only
  rw [ite_eq_right (fun h => by have := Int.emod_eq_of_lt (a := t) (b := s) (by lia) (by lia); lia)]
  exact H t ht1 ht2

theorem stride_mod {j s r : Int} (H : Tabulates a lo hi (fun t => if t % s = r ∧ t < j then g t else f t))
    (hlo : 0 ≤ lo) {i : Int} {v : α} (hij : i = j + 1) (hs : 0 < s) (hr : j % s = r) (h0 : 0 ≤ j)
    (hj : j < a.length) (hv : v = g j) :
    Tabulates (a⟦i ↦ v⟧) lo hi (fun t => if t % s = r ∧ t < j + s then g t else f t) := by
  intro t ht1 ht2
  have e1 := H t ht1 ht2
  dsimp only at e1 ⊢
  rw [idx_iset (by lia) (by lia) (by lia)]
  by_cases e : t = j
  · rw [ite_eq_left (by lia), ite_eq_left ⟨e ▸ hr, by lia⟩, hv, e]
  · rw [ite_eq_right (by lia), e1]
    by_cases hm : t % s = r
    · by_cases h1 : t < j
      · rw [ite_eq_left ⟨hm, h1⟩, ite_eq_left ⟨hm, by lia⟩]
      · have far : ¬t < j + s := fun h2 => by
          have q2 : (t - j) % s = 0 := by rw [Int.sub_emod, hm, hr, Int.sub_self, Int.zero_emod]
          have q3 : (t - j) % s = t - j := Int.emod_eq_of_lt (by lia) (by lia)
          lia
        rw [ite_eq_right (fun h => h1 h.2), ite_eq_right (fun h => far h.2)]
    · rw [ite_eq_right (fun h => hm h.1), ite_eq_right (fun h => hm h.1)]

theorem finish_mod {j s r : Int} (H : Tabulates a lo hi (fun t => if t % s = r ∧ t < j then g t else f t))
    (h : hi ≤ j) : Tabulates a lo hi (fun t => if t % s = r then g t else f t) := by
  refine H.congr fun t _ ht => ?_
  by_cases hm : t % s = r
  · rw [ite_eq_left ⟨hm, by lia⟩, ite_eq_left hm]
  · rw [ite_eq_right (fun h => hm h.1), ite_eq_right hm]

theorem mirror {F : Int → β → α} {c : List β} (H : Tabulates a lo hi (fun t => F t c⟦t + 1⟧)) (hlo : 0 ≤ lo)
    {i j : Int} {v : β} {w : α} (hij : i = j + 1) (h0 : 0 ≤ j) (ha : j < a.length) (hc : j < c.length)
    (hw : w = F j v) : Tabulates (a⟦i ↦ w⟧) lo hi (fun t => F t (c⟦i ↦ v⟧)⟦t + 1⟧) := by
  intro t ht1 ht2
  dsimp only
  rw [idx_iset (by lia) (by lia) (by lia), idx_iset (by lia) (by lia) (by lia)]
  by_cases e : t = j
  · rw [ite_eq_left (by lia), ite_eq_left (by lia), hw, e]
  · rw [ite_eq_right (by lia), ite_eq_right (by lia)]
    exact H t ht1 ht2

theorem push (H : Tabulates a lo hi f) (hlo : 0 ≤ lo) (hl : (a.length : Int) = hi) {v : α} (hv : v = f hi) :
    Tabulates (a ++ [v]) lo (hi + 1) f := by
  intro t ht1 ht2
  by_cases e : t = hi
  · rw [idx_append_right _ _ _ (by lia), show t + 1 - a.length = 1 by lia, hv, e]
    rfl
  · rw [idx_append_left _ _ _ (by lia) (by lia)]
    exact H t ht1 (by lia)

theorem map (H : Tabulates a lo hi f) (hlo : 0 ≤ lo) (hhi : hi ≤ a.length) (g : α → β) :
    Tabulates (a.map g) lo hi (fun t => g (f t)) := by
  intro t ht1 ht2
  dsimp only
  rw [idx_map g (by lia) (by lia), H t ht1 ht2]

theorem append_left (H : Tabulates a lo hi f) (hlo : 0 ≤ lo) (hhi : hi ≤ a.length) (b : List α) :
    Tabulates (a ++ b) lo hi f := by
  intro t ht1 ht2
  rw [idx_append_left _ _ _ (by lia) (by lia)]
  exact H t ht1 ht2

theorem append_right (H : Tabulates b lo hi f) (hlo : 0 ≤ lo) (a : List α) :
    Tabulates (a ++ b) (lo + a.length) (hi + a.length) (fun t => f (t - a.length)) := by
  intro t ht1 ht2
  dsimp only
  rw [idx_append_right _ _ _ (by lia), show t + 1 - a.length = t - a.length + 1 by lia]
  exact H _ (by lia) (by lia)

theorem take (H : Tabulates a lo hi f) (hlo : 0 ≤ lo) {n : Nat} (h : hi ≤ n) : Tabulates (a.take n) lo hi f := by
  intro t ht1 ht2
  rw [idx_take _ _ _ (by lia) (by lia)]
  exact H t ht1 ht2

theorem of_take {n : Nat} (H : Tabulates (a.take n) lo hi f) (hlo : 0 ≤ lo) (h : hi ≤ n) : Tabulates a lo hi f := by
  intro t ht1 ht2
  rw [← idx_take _ n _ (by lia) (by lia)]
  exact H t ht1 ht2

theorem replicate (n : Nat) (v : α) (hlo : 0 ≤ lo) (h : hi ≤ n) :
    Tabulates (List.replicate n v) lo hi (fun _ => v) :=
  fun _ ht1 ht2 => idx_replicate n v (by lia) (by lia)

theorem map_irange (f : Int → α) {n : Int} (hlo : 0 ≤ lo) (h : hi ≤ n) :
    Tabulates ((irange 0 (n - 1)).map f) lo hi f := by
  intro t ht1 ht2
  have e := idx_irange_map f (a := 0) (b := n - 1) (k := t) (by lia) (by lia)
  rwa [show t - 0 + 1 = t + 1 by lia] at e

theorem ext {n : Int} (Ha : Tabulates a 0 n f) (Hb : Tabulates b 0 n f) (la : (a.length : Int) = n)
    (lb : (b.length : Int) = n) : a = b :=
  list_ext_idx (by lia) fun k h1 h2 => by
    have ea := Ha (k - 1) (by lia) (by lia)
    have eb := Hb (k - 1) (by lia) (by lia)
    rw [Int.sub_add_cancel] at ea eb
    rw [ea, eb]

theorem eq_map_irange {n : Int} (H : Tabulates a 0 n f) (hl : (a.length : Int) = n) :
    a = (irange 0 (n - 1)).map f :=
  H.ext (map_irange f (Int.le_refl 0) (Int.le_refl n)) hl (by simp only [List.length_map, length_irange]; lia)

theorem take_eq_map_irange {n : Int} (H : Tabulates a 0 n f) (h0 : 0 ≤ n) (hn : n ≤ a.length) :
    a.take n.toNat = (irange 0 (n - 1)).map f :=
  eq_map_irange (H.take (Int.le_refl 0) (by lia)) (length_take_toNat a n h0 hn)

theorem of_irange {F : Int → α} (H : ∀ k ∈ irange lo hi, a⟦k⟧ = F k) :
    Tabulates a (lo - 1) hi (fun t => F (t + 1)) :=
  fun t ht1 ht2 => H (t + 1) (mem_irange.mpr ⟨by lia, by lia⟩)

theorem to_irange (H : Tabulates a lo hi f) : ∀ k ∈ irange (lo + 1) hi, a⟦k⟧ = f (k - 1) := by
  intro k hk
  have e := H (k - 1) (by have := (mem_irange.mp hk).1; lia) (by have := (mem_irange.mp hk).2; lia)
  rwa [Int.sub_add_cancel] at e

end Tabulates

end Vjl
