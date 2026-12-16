/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Enumeration

open Vjl

namespace Partitions

variable {w C ms sums : List Int} {r l l' : Nat} {t s k : Int}

theorem Lst_succ (w C : List Int) (l : Nat) (t s : Int) :
    Lst w C (l + 1) t s = Below w C (l + 1) ((min (cap C (l + 1)) t).toNat + 1) t s := by
  rw [Lst]
  rfl

theorem Below_zero (w C : List Int) (l : Nat) (t s : Int) : Below w C l 0 t s = [] := by
  simp [Below]

theorem Below_succ (w C : List Int) (l m : Nat) (t s : Int) :
    Below w C l (m + 1) t s =
      (Lst w C (l - 1) (t - (m : Int)) (s - (m : Int) * w⟦(l : Int)⟧)).map (List.replicate m w⟦(l : Int)⟧ ++ ·) ++
        Below w C l m t s := by
  simp [Below, List.range_succ]

theorem Below_drop (w C : List Int) (l m n : Nat) (t s : Int)
    (empty : ∀ a : Nat, n ≤ a → a < m → Lst w C (l - 1) (t - (a : Int)) (s - (a : Int) * w⟦(l : Int)⟧) = []) :
    Below w C l m t s = Below w C l (min m n) t s := by
  induction m with
  | zero => simp
  | succ m ih =>
    by_cases small : m + 1 ≤ n
    · rw [Nat.min_eq_left small]
    · have same : min (m + 1) n = min m n := by grind
      rw [Below_succ, empty m (by lia) (by lia), ih (fun a above below => empty a above (by lia)), same]
      simp

theorem Below_nil (w C : List Int) (l m : Nat) (t s : Int)
    (empty : ∀ a : Nat, a < m → Lst w C (l - 1) (t - (a : Int)) (s - (a : Int) * w⟦(l : Int)⟧) = []) :
    Below w C l m t s = [] := by
  rw [Below_drop w C l m 0 t s (fun a _ small => empty a small), Nat.min_zero, Below_zero]

theorem cap_succ (C : List Int) (l : Nat) : cap C (l + 1) = C⟦(l : Int) + 1 + 1⟧ - C⟦(l : Int) + 1⟧ := by
  unfold cap
  push_cast
  rfl

theorem Lst_neg (w C : List Int) (l : Nat) (s : Int) (negative : t < 0) : Lst w C l t s = [] := by
  induction l generalizing s with
  | zero => simp [Lst]; lia
  | succ l ih =>
    have none : (min (cap C (l + 1)) t).toNat = 0 := by grind
    rw [Lst_succ, none, Below_succ, Below_zero]
    simp [ih]

theorem Lst_zero (w C : List Int) (l : Nat) (s : Int) : Lst w C l 0 s = if s = 0 then [[]] else [] := by
  induction l generalizing s with
  | zero => simp [Lst]
  | succ l ih =>
    have none : (min (cap C (l + 1)) 0).toNat = 0 := by grind
    rw [Lst_succ, none, Below_succ, Below_zero]
    simp only [Nat.add_sub_cancel, Int.natCast_zero, Int.sub_zero, Int.zero_mul, ih]
    split <;> simp

theorem Lst_level_zero (w C : List Int) (s : Int) (positive : 1 ≤ t) : Lst w C 0 t s = [] := by
  simp [Lst]
  lia

theorem C_nonneg (D : Levels w C r) (level : l ≤ r) : 0 ≤ C⟦(l : Int) + 1⟧ := by
  induction l with
  | zero => simp [D.C_zero]
  | succ l ih =>
    have step := D.cap_nonneg (l + 1) (by lia) level
    rw [cap_succ] at step
    have previous := ih (by lia)
    push_cast
    lia

theorem C_mono (D : Levels w C r) (below : l' ≤ l) (level : l ≤ r) : C⟦(l' : Int) + 1⟧ ≤ C⟦(l : Int) + 1⟧ := by
  induction l with
  | zero =>
    have same : l' = 0 := by lia
    simp [same]
  | succ l ih =>
    by_cases same : l' = l + 1
    · simp [same]
    · have step := D.cap_nonneg (l + 1) (by lia) level
      rw [cap_succ] at step
      have previous := ih (by lia) (by lia)
      push_cast
      lia

theorem w_mono (D : Levels w C r) (positive : 1 ≤ l') (below : l' ≤ l) (level : l ≤ r) :
    w⟦(l' : Int)⟧ ≤ w⟦(l : Int)⟧ := by
  induction l with
  | zero => lia
  | succ l ih =>
    by_cases same : l' = l + 1
    · simp [same]
    · have step := D.w_inc l (by lia) (by lia)
      have previous := ih (by lia) (by lia)
      push_cast
      lia

theorem MaxS_nonpos (w C : List Int) (l : Nat) (nonpositive : t ≤ 0) : MaxS w C l t = 0 := by
  cases l <;> simp [MaxS, nonpositive]

theorem MaxS_succ (w C : List Int) (l : Nat) (positive : 0 < t) :
    MaxS w C (l + 1) t =
      min (cap C (l + 1)) t * w⟦((l + 1 : Nat) : Int)⟧ + MaxS w C l (t - min (cap C (l + 1)) t) := by
  rw [MaxS, ite_eq_right (by lia)]

theorem MaxS_succ' (D : Levels w C r) (level : l + 1 ≤ r) (nonnegative : 0 ≤ t) :
    MaxS w C (l + 1) t =
      min (cap C (l + 1)) t * w⟦((l + 1 : Nat) : Int)⟧ + MaxS w C l (t - min (cap C (l + 1)) t) := by
  by_cases zero : t = 0
  · have capacity := D.cap_nonneg (l + 1) (by lia) level
    have none : min (cap C (l + 1)) t = 0 := by grind
    rw [none, MaxS_nonpos w C (l + 1) (by lia), MaxS_nonpos w C l (by lia)]
    lia
  · exact MaxS_succ w C l (by lia)

theorem MaxS_step (D : Levels w C r) (level : l ≤ r) (B : Int) (nonnegative : 0 ≤ B)
    (bound : 1 ≤ l → w⟦(l : Int)⟧ ≤ B) (j : Int) : MaxS w C l (j + 1) ≤ MaxS w C l j + B := by
  induction l generalizing j with
  | zero => simp [MaxS, nonnegative]
  | succ l ih =>
    by_cases negative : j < 0
    · rw [MaxS_nonpos w C (l + 1) (by lia : j + 1 ≤ 0), MaxS_nonpos w C (l + 1) (by lia : j ≤ 0)]
      lia
    · have capacity := D.cap_nonneg (l + 1) (by lia) level
      have value := bound (by lia)
      have previous := ih (by lia) (fun positive => Int.le_trans (w_mono D positive (by lia) level) value)
      rw [MaxS_succ' D level (by lia : 0 ≤ j + 1), MaxS_succ' D level (by lia : 0 ≤ j)]
      by_cases inside : j < cap C (l + 1)
      · have more : min (cap C (l + 1)) (j + 1) = j + 1 := by grind
        have fewer : min (cap C (l + 1)) j = j := by grind
        rw [more, fewer, Int.sub_self, Int.sub_self, Int.add_mul, Int.one_mul]
        lia
      · have more : min (cap C (l + 1)) (j + 1) = cap C (l + 1) := by grind
        have fewer : min (cap C (l + 1)) j = cap C (l + 1) := by grind
        have next := previous (j - cap C (l + 1))
        have same : j - cap C (l + 1) + 1 = j + 1 - cap C (l + 1) := by lia
        rw [same] at next
        rw [more, fewer]
        lia

theorem MaxS_lipschitz (D : Levels w C r) (level : l ≤ r) (B : Int) (nonnegative : 0 ≤ B)
    (bound : 1 ≤ l → w⟦(l : Int)⟧ ≤ B) {j j' : Int} (order : j ≤ j') :
    MaxS w C l j' ≤ MaxS w C l j + (j' - j) * B := by
  have steps : ∀ n : Nat, MaxS w C l (j + (n : Int)) ≤ MaxS w C l j + (n : Int) * B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have step := MaxS_step D level B nonnegative bound (j + (n : Int))
      have same : j + ((n + 1 : Nat) : Int) = j + (n : Int) + 1 := by lia
      rw [same]
      push_cast
      rw [Int.add_mul, Int.one_mul]
      lia
  have total := steps (j' - j).toNat
  have same : ((j' - j).toNat : Int) = j' - j := by lia
  have target : j + (j' - j) = j' := by lia
  rw [same, target] at total
  exact total

theorem MaxS_le_sums (D : Levels w C r) (T : SumTable w C r sums) (level : l ≤ r) (t : Int) :
    MaxS w C l t ≤ sums⟦(l : Int) + 1⟧ := by
  induction l generalizing t with
  | zero => simp [MaxS, T.1]
  | succ l ih =>
    have capacity := D.cap_nonneg (l + 1) (by lia) level
    have value := D.w_pos (l + 1) (by lia) level
    have total := T.2 (l + 1) (by lia) level
    have full : 0 ≤ cap C (l + 1) * w⟦((l + 1 : Nat) : Int)⟧ := Int.mul_nonneg capacity (by lia)
    by_cases nonpositive : t ≤ 0
    · rw [MaxS_nonpos w C (l + 1) nonpositive]
      have rest := ih (by lia) 0
      rw [MaxS_nonpos w C l (Int.le_refl 0)] at rest
      lia
    · rw [MaxS_succ w C l (by lia)]
      have product : min (cap C (l + 1)) t * w⟦((l + 1 : Nat) : Int)⟧ ≤ cap C (l + 1) * w⟦((l + 1 : Nat) : Int)⟧ :=
        Int.mul_le_mul_of_nonneg_right (by grind) (by grind)
      have rest := ih (by grind) (t - min (cap C (l + 1)) t)
      lia

theorem MaxS_closed (D : Levels w C r) (T : SumTable w C r sums) (p l : Nat) (positive : 1 ≤ p) (below : p ≤ l)
    (level : l ≤ r) (lower : C⟦(p : Int)⟧ ≤ C⟦(l : Int) + 1⟧ - t) (upper : C⟦(l : Int) + 1⟧ - t < C⟦(p : Int) + 1⟧) :
    MaxS w C l t =
      sums⟦(l : Int) + 1⟧ - sums⟦(p : Int) + 1⟧ + (C⟦(p : Int) + 1⟧ - (C⟦(l : Int) + 1⟧ - t)) * w⟦(p : Int)⟧ := by
  induction l generalizing t with
  | zero => lia
  | succ l ih =>
    have capacity := D.cap_nonneg (l + 1) (by lia) level
    have size := cap_succ C l
    have total := T.2 (l + 1) (by lia) level
    push_cast at lower upper total ⊢
    by_cases same : p = l + 1
    · subst same
      push_cast at lower upper total ⊢
      have whole : min (cap C (l + 1)) t = t := by grind
      rw [MaxS_succ w C l (by lia), whole, Int.sub_self, MaxS_nonpos w C l (Int.le_refl 0)]
      push_cast
      have same : C⟦(l : Int) + 1 + 1⟧ - (C⟦(l : Int) + 1 + 1⟧ - t) = t := by lia
      rw [same]
      lia
    · have order := C_mono D (l' := p) (l := l) (by lia) (by lia)
      have whole : min (cap C (l + 1)) t = cap C (l + 1) := by grind
      have previous := ih (t := t - cap C (l + 1)) (by lia) (by lia) (by lia) (by lia)
      rw [MaxS_succ w C l (by lia), whole, previous]
      have same : C⟦(l : Int) + 1⟧ - (t - cap C (l + 1)) = C⟦(l : Int) + 1 + 1⟧ - t := by lia
      rw [same]
      push_cast
      lia

theorem Lst_capacity (D : Levels w C r) (level : l ≤ r) (s : Int) (exceeds : C⟦(l : Int) + 1⟧ < t) :
    Lst w C l t s = [] := by
  induction l generalizing t s with
  | zero =>
    have zero := D.C_zero
    simp at exceeds
    simp [Lst]
    lia
  | succ l ih =>
    have capacity := D.cap_nonneg (l + 1) (by lia) level
    have size := cap_succ C l
    push_cast at exceeds
    rw [Lst_succ]
    apply Below_nil
    intro a small
    simp only [Nat.add_sub_cancel]
    exact ih (by grind) _ (by grind)

theorem Lst_upper (D : Levels w C r) (level : l ≤ r) (exceeds : MaxS w C l t < s) : Lst w C l t s = [] := by
  induction l generalizing t s with
  | zero =>
    simp [MaxS] at exceeds
    simp [Lst]
    lia
  | succ l ih =>
    by_cases negative : t < 0
    · exact Lst_neg w C (l + 1) s negative
    · have capacity := D.cap_nonneg (l + 1) (by lia) level
      rw [MaxS_succ' D level (by lia)] at exceeds
      rw [Lst_succ]
      apply Below_nil
      intro a small
      simp only [Nat.add_sub_cancel]
      apply ih (by lia)
      have value := D.w_pos (l + 1) (by lia) level
      have bound := MaxS_lipschitz D (l := l) (by lia) w⟦((l + 1 : Nat) : Int)⟧ (by lia)
        (fun positive => w_mono D positive (by lia) level)
        (j := t - min (cap C (l + 1)) t) (j' := t - (a : Int)) (by grind)
      have split : (t - (a : Int) - (t - min (cap C (l + 1)) t)) * w⟦((l + 1 : Nat) : Int)⟧ =
          min (cap C (l + 1)) t * w⟦((l + 1 : Nat) : Int)⟧ - (a : Int) * w⟦((l + 1 : Nat) : Int)⟧ := by
        rw [← Int.sub_mul]
        congr 1
        lia
      lia

theorem ms_step (D : Levels w C r) (M : MinTable w C r k ms) (B : Int)
    (bound : ∀ i : Nat, 1 ≤ i → i ≤ l → w⟦(i : Int)⟧ ≤ B) {j : Int} (positive : 1 ≤ j) (bounded : j ≤ k)
    (capacity : j ≤ C⟦(l : Int) + 1⟧) : ms⟦j + 1⟧ ≤ ms⟦j⟧ + B := by
  obtain ⟨p, positive', level', above, _, step⟩ := M.step j positive bounded
  obtain ⟨p, rfl⟩ : ∃ n, p = n + 1 := ⟨p - 1, by lia⟩
  have inside : p + 1 ≤ l := by
    apply Classical.byContradiction
    intro outside
    have order := C_mono D (l' := l) (l := p) (by lia) (by lia)
    push_cast at above
    lia
  have value := bound (p + 1) positive' inside
  lia

theorem ms_lipschitz (D : Levels w C r) (M : MinTable w C r k ms) (B : Int)
    (bound : ∀ i : Nat, 1 ≤ i → i ≤ l → w⟦(i : Int)⟧ ≤ B) {i j : Int} (nonnegative : 0 ≤ i) (order : i ≤ j)
    (bounded : j ≤ k) (capacity : j ≤ C⟦(l : Int) + 1⟧) : ms⟦j + 1⟧ ≤ ms⟦i + 1⟧ + (j - i) * B := by
  have steps : ∀ n : Nat, i + (n : Int) ≤ j → ms⟦i + (n : Int) + 1⟧ ≤ ms⟦i + 1⟧ + (n : Int) * B := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro inside
      have previous := ih (by lia)
      have step := ms_step D M B bound (j := i + (n : Int) + 1) (by lia) (by lia) (by lia)
      have same : i + ((n + 1 : Nat) : Int) = i + (n : Int) + 1 := by lia
      rw [same]
      push_cast
      rw [Int.add_mul, Int.one_mul]
      lia
  have total := steps (j - i).toNat (by lia)
  have same : ((j - i).toNat : Int) = j - i := by lia
  have target : i + (j - i) = j := by lia
  rw [same, target] at total
  exact total

theorem Lst_lower (D : Levels w C r) (M : MinTable w C r k ms) (level : l ≤ r) (nonnegative : 0 ≤ t) (bounded : t ≤ k)
    (below : s < ms⟦t + 1⟧) : Lst w C l t s = [] := by
  induction l generalizing t s with
  | zero =>
    have zero := M.zero
    simp [Lst]
    intro none
    subst none
    simp at below
    lia
  | succ l ih =>
    by_cases exceeds : C⟦((l + 1 : Nat) : Int) + 1⟧ < t
    · exact Lst_capacity D level s exceeds
    · rw [Lst_succ]
      apply Below_nil
      intro a small
      simp only [Nat.add_sub_cancel]
      apply ih (by grind) (by grind) (by grind)
      have bound := ms_lipschitz D M (l := l + 1) w⟦((l + 1 : Nat) : Int)⟧
        (fun i positive below => w_mono D positive below level)
        (i := t - (a : Int)) (j := t) (by grind) (by grind) bounded (by grind)
      have same : t - (t - (a : Int)) = (a : Int) := by lia
      rw [same] at bound
      lia

theorem Lst_skip (D : Levels w C r) (M : MinTable w C r k ms) (positive : 1 ≤ l) (level : l ≤ r) (parts : 1 ≤ t)
    (bounded : t ≤ k) (large : s - ms⟦t⟧ < w⟦(l : Int)⟧) : Lst w C l t s = Lst w C (l - 1) t s := by
  have _ := parts
  obtain ⟨l, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by lia⟩
  have capacity := D.cap_nonneg (l + 1) (by lia) level
  have size := cap_succ C l
  have value := D.w_pos (l + 1) (by lia) level
  rw [Lst_succ, Below_drop w C (l + 1) _ 1 t s, Nat.min_eq_right (by grind), Below_succ, Below_zero]
  · simp
  · intro a positive small
    simp only [Nat.add_sub_cancel]
    by_cases exceeds : C⟦(l : Int) + 1⟧ < t - (a : Int)
    · exact Lst_capacity D (by lia) _ exceeds
    · apply Lst_lower D M (by grind) (by grind) (by grind)
      have bound := ms_lipschitz D M (l := l + 1) w⟦((l + 1 : Nat) : Int)⟧
        (fun i positive below => w_mono D positive below level)
        (i := t - (a : Int)) (j := t - 1) (by grind) (by grind) (by grind) (by push_cast; grind)
      have split : (t - 1 - (t - (a : Int))) * w⟦((l + 1 : Nat) : Int)⟧ =
          (a : Int) * w⟦((l + 1 : Nat) : Int)⟧ - w⟦((l + 1 : Nat) : Int)⟧ := by
        have same : t - 1 - (t - (a : Int)) = (a : Int) - 1 := by lia
        rw [same, Int.sub_mul, Int.one_mul]
      have same : t - 1 + 1 = t := by lia
      rw [same] at bound
      lia

theorem Lst_skip_to (D : Levels w C r) (M : MinTable w C r k ms) (below : l' ≤ l) (level : l ≤ r) (parts : 1 ≤ t)
    (bounded : t ≤ k) (large : ∀ j : Nat, l' < j → j ≤ l → s - ms⟦t⟧ < w⟦(j : Int)⟧) :
    Lst w C l t s = Lst w C l' t s := by
  induction l with
  | zero =>
    have same : l' = 0 := by lia
    rw [same]
  | succ l ih =>
    by_cases same : l' = l + 1
    · rw [same]
    · rw [Lst_skip D M (by lia) level parts bounded (large (l + 1) (by lia) (by lia))]
      exact ih (by lia) (by lia) (fun j above below => large j above (by lia))

theorem Below_low (D : Levels w C r) (M : MinTable w C r k ms) (positive : 1 ≤ l) (level : l ≤ r) (bounded : t ≤ k)
    (a : Nat) (capacity : t - (a : Int) ≤ C⟦(l : Int)⟧) (below : s - (a : Int) * w⟦(l : Int)⟧ < ms⟦t - (a : Int) + 1⟧)
    (m : Nat) : Below w C l m t s = Below w C l (min m a) t s := by
  obtain ⟨l, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by lia⟩
  apply Below_drop
  intro a' above small
  simp only [Nat.add_sub_cancel]
  by_cases negative : t - (a' : Int) < 0
  · exact Lst_neg w C l _ negative
  · apply Lst_lower D M (by lia) (by lia) (by lia)
    push_cast at capacity
    have bound := ms_lipschitz D M (l := l) w⟦((l + 1 : Nat) : Int)⟧
      (fun i positive below => w_mono D positive (by lia) level)
      (i := t - (a' : Int)) (j := t - (a : Int)) (by lia) (by lia) (by lia) (by lia)
    have split : (t - (a : Int) - (t - (a' : Int))) * w⟦((l + 1 : Nat) : Int)⟧ =
        (a' : Int) * w⟦((l + 1 : Nat) : Int)⟧ - (a : Int) * w⟦((l + 1 : Nat) : Int)⟧ := by
      rw [← Int.sub_mul]
      congr 1
      lia
    lia

theorem Below_high (D : Levels w C r) (positive : 1 ≤ l) (level : l ≤ r) (b : Nat)
    (exceeds : C⟦(l : Int)⟧ < t - (b : Int) ∨ MaxS w C (l - 1) (t - (b : Int)) < s - (b : Int) * w⟦(l : Int)⟧) :
    Below w C l (b + 1) t s = [] := by
  obtain ⟨l, rfl⟩ : ∃ n, l = n + 1 := ⟨l - 1, by lia⟩
  apply Below_nil
  intro a small
  simp only [Nat.add_sub_cancel] at exceeds ⊢
  push_cast at exceeds
  rcases exceeds with exceeds | exceeds
  · exact Lst_capacity D (by lia) _ (by lia)
  · apply Lst_upper D (by lia)
    have value := D.w_pos (l + 1) (by lia) level
    have bound := MaxS_lipschitz D (l := l) (by lia) w⟦((l + 1 : Nat) : Int)⟧ (by lia)
      (fun positive => w_mono D positive (by lia) level)
      (j := t - (b : Int)) (j' := t - (a : Int)) (by lia)
    have split : (t - (a : Int) - (t - (b : Int))) * w⟦((l + 1 : Nat) : Int)⟧ =
        (b : Int) * w⟦((l + 1 : Nat) : Int)⟧ - (a : Int) * w⟦((l + 1 : Nat) : Int)⟧ := by
      rw [← Int.sub_mul]
      congr 1
      lia
    push_cast at bound split ⊢
    lia

theorem parts_append (w : List Int) (f g : List (Int × Int)) : parts w (f ++ g) = parts w f ++ parts w g := by
  induction f with
  | nil => simp [parts]
  | cons frame f ih =>
    obtain ⟨l, a⟩ := frame
    simp [parts, ih]

theorem used_append (f g : List (Int × Int)) : used (f ++ g) = used f + used g := by
  induction f with
  | nil => simp [used]
  | cons frame f ih =>
    obtain ⟨l, a⟩ := frame
    simp [used, ih]
    lia

theorem usedSum_append (w : List Int) (f g : List (Int × Int)) : usedSum w (f ++ g) = usedSum w f + usedSum w g := by
  induction f with
  | nil => simp [usedSum]
  | cons frame f ih =>
    obtain ⟨l, a⟩ := frame
    simp [usedSum, ih]
    lia

theorem weight_append (base : Nat) (f g : List (Int × Int)) : weight base (f ++ g) = weight base f + weight base g := by
  induction f with
  | nil => simp [weight]
  | cons frame f ih =>
    obtain ⟨l, a⟩ := frame
    simp [weight, ih]
    lia

theorem Tail_append (w C : List Int) (f g : List (Int × Int)) (t s : Int) (pre : List Int) :
    Tail w C (f ++ g) t s pre =
      Tail w C g (t - used f) (s - usedSum w f) (pre ++ parts w f) ++ Tail w C f t s pre := by
  induction f generalizing t s pre with
  | nil => simp [Tail, used, usedSum, parts]
  | cons frame f ih =>
    obtain ⟨l, a⟩ := frame
    simp [Tail, used, usedSum, parts, ih, Int.sub_sub, List.append_assoc]

theorem weight_lt_of_pos {K top : Int} {base : Nat} {g : List (Int × Int)} (descending : Desc K top g)
    (small : K < base) (nonnegative : 0 ≤ top) (positive : 0 < base) : weight base g < base ^ (top.toNat + 1) := by
  induction g generalizing top with
  | nil => exact Nat.pow_pos positive
  | cons frame g ih =>
    obtain ⟨l, a⟩ := frame
    obtain ⟨level, below, count, bounded, rest⟩ := descending
    have previous := ih rest (by lia)
    have same : (l - 1).toNat + 1 = l.toNat := by lia
    rw [same] at previous
    have digit : (a.toNat + 1) * base ^ l.toNat ≤ base * base ^ l.toNat :=
      Nat.mul_le_mul_right _ (by lia)
    have power : base ^ (l.toNat + 1) ≤ base ^ (top.toNat + 1) :=
      Nat.pow_le_pow_right positive (by lia)
    rw [Nat.pow_succ, Nat.mul_comm] at power
    rw [Nat.add_mul, Nat.one_mul] at digit
    simp only [weight]
    lia

theorem weight_lt {K top : Int} {base : Nat} {g : List (Int × Int)} (descending : Desc K top g) (small : K < base)
    (nonnegative : 0 ≤ top) (positive : 0 < base) : weight base g < base ^ (top.toNat + 1) :=
  weight_lt_of_pos descending small nonnegative positive

theorem parts_length {K top : Int} {g : List (Int × Int)} (descending : Desc K top g) :
    ((parts w g).length : Int) = used g := by
  induction g generalizing top with
  | nil => simp [parts, used]
  | cons frame g ih =>
    obtain ⟨l, a⟩ := frame
    obtain ⟨-, -, positive, -, rest⟩ := descending
    have previous := ih rest
    simp [parts, used]
    grind

end Partitions
