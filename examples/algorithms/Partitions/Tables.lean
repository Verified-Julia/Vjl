/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Program


open Vjl Vjl.Logic

namespace Partitions

structure Filled (C sums : List Int) (n k : Int) (v mu : List Int) (l : Int) : Prop where
  C_zero : C⟦1⟧ = 0
  sums_zero : sums⟦1⟧ = 0
  caps : ∀ j : Nat, 1 ≤ j → (j : Int) < l → cap C j = available n k v mu j
  prefixes : ∀ j : Nat, (j : Int) < l → sums⟦(j : Int) + 1⟧ = availablePrefix n k v mu j
  counts : C⟦l⟧ ≤ sums⟦l⟧

theorem Filled.table {C sums : List Int} {n k : Int} {v mu : List Int} {r : Int}
    (filled : Filled C sums n k v mu (r + 1)) : SumTable v C r.toNat sums := by
  refine ⟨filled.sums_zero, fun j low high => ?_⟩
  have current := filled.prefixes j (by lia)
  have previous := filled.prefixes (j - 1) (by lia)
  have step := availablePrefix_succ n k v mu (j - 1)
  rw [show j - 1 + 1 = j by lia, show ((j - 1 : Nat) : Int) + 1 = (j : Int) by lia] at step
  rw [show ((j - 1 : Nat) : Int) + 1 = (j : Int) by lia] at previous
  rw [filled.caps j low (by lia), current, previous, step]

theorem CapLoop.step {old_C C old_sums sums : List Int} {n k : Int} {v w mu : List Int} {r c : Int}
    {l_next l_iter : Int × Int × Unit} (inv : CapLoop old_C C old_sums sums n k v w mu r l_next l_iter)
    (count : c = min (min mu⟦l_next.1⟧ k) (n.tdiv v⟦l_next.1⟧)) :
    (l_next.1 ≤ mu.length ∧ l_next.1 ≤ v.length ∧ l_next.1 ≤ w.length ∧ l_next.1 + 1 ≤ C.length ∧
      l_next.1 + 1 ≤ sums.length) ∧
    (v⟦l_next.1⟧ ≠ 0 ∧ 0 ≤ n.tdiv v⟦l_next.1⟧ ∧ n.tdiv v⟦l_next.1⟧ ≤ n) ∧
    (0 ≤ c ∧ C⟦l_next.1⟧ + c ≤ IntTy.i64.max ∧ 0 ≤ c * w⟦l_next.1⟧ ∧ c * w⟦l_next.1⟧ ≤ IntTy.i64.max ∧
      0 ≤ sums⟦l_next.1⟧ ∧ sums⟦l_next.1⟧ + c * w⟦l_next.1⟧ ≤ IntTy.i64.max) ∧
    Filled (C.set (l_next.1 + 1 - 1).toNat (C⟦l_next.1⟧ + c))
      (sums.set (l_next.1 + 1 - 1).toNat (sums⟦l_next.1⟧ + c * w⟦l_next.1⟧)) n k v mu (l_next.1 + 1) := by
  obtain ⟨l, state, rest⟩ := l_next
  simp only at inv count ⊢
  have input := inv.input
  have same := input.same
  subst same
  have l_lo := inv.l_lo
  have l_hi := inv.l_hi
  simp only at l_lo l_hi
  have r_hi := input.r_hi
  have lengths : (mu.length : Int) = w.length := input.values.1
  have C_len : (C.length : Int) = r + 1 := by rw [inv.C_len]; exact input.C_len
  have sums_len : (sums.length : Int) = r + 1 := by rw [inv.sums_len]; exact input.sums_len
  have small := input.small l l_lo l_hi
  have positive := (values_pos input.values l l_lo (by lia)).1
  have available_l := available_eq (k := k) input.values l l_lo (by lia) small
  rw [← count] at available_l
  have c_lo := available_nonneg input.values input.n_lo input.k_lo l
  have c_mul := available_mul_le input.values input.n_lo input.k_lo l
  rw [available_l] at c_lo c_mul
  have step := availablePrefix_succ n k w mu (l.toNat - 1)
  rw [show l.toNat - 1 + 1 = l.toNat by lia, show ((l.toNat - 1 : Nat) : Int) + 1 = l by lia, available_l] at step
  have total := availablePrefix_le input.values input.n_lo input.k_lo l.toNat (by lia)
  have fit := input.fit
  have previous := inv.prefixes (l.toNat - 1) (by simp only; lia)
  rw [show ((l.toNat - 1 : Nat) : Int) + 1 = l by lia] at previous
  have start := availablePrefix_mono input.values input.n_lo input.k_lo 0 (l.toNat - 1) (by lia)
  rw [availablePrefix_zero] at start
  have counts := inv.counts
  simp only at counts
  have quotient_lo : 0 ≤ n.tdiv w⟦l⟧ := Int.tdiv_nonneg input.n_lo (Int.le_of_lt positive)
  have quotient_hi : n.tdiv w⟦l⟧ ≤ n := Int.tdiv_le_self _ input.n_lo
  have product_lo := Int.mul_nonneg c_lo (Int.le_of_lt positive)
  have product_c : c ≤ c * w⟦l⟧ := by
    have scaled := Int.mul_le_mul_of_nonneg_left (show 1 ≤ w⟦l⟧ by lia) c_lo
    lia
  have max := i64_max
  have C_set : ∀ i : Int, 1 ≤ i → i ≤ l →
      (C.set (l + 1 - 1).toNat (C⟦l⟧ + c))⟦i⟧ = C⟦i⟧ := by
    intro i low high
    rw [Vjl.idx_set, ite_eq_right (by lia)]
  have C_new : (C.set (l + 1 - 1).toNat (C⟦l⟧ + c))⟦l + 1⟧ = C⟦l⟧ + c := by
    rw [Vjl.idx_set, ite_eq_left (by lia), ite_eq_left (by lia)]
  have sums_set : ∀ i : Int, 1 ≤ i → i ≤ l →
      (sums.set (l + 1 - 1).toNat (sums⟦l⟧ + c * w⟦l⟧))⟦i⟧ = sums⟦i⟧ := by
    intro i low high
    rw [Vjl.idx_set, ite_eq_right (by lia)]
  have sums_new : (sums.set (l + 1 - 1).toNat (sums⟦l⟧ + c * w⟦l⟧))⟦l + 1⟧ = sums⟦l⟧ + c * w⟦l⟧ := by
    rw [Vjl.idx_set, ite_eq_left (by lia), ite_eq_left (by lia)]
  refine ⟨⟨by lia, by lia, by lia, by lia, by lia⟩, ⟨by lia, quotient_lo, quotient_hi⟩,
    ⟨c_lo, by lia, product_lo, by lia, by lia, by lia⟩, ?_⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · rw [C_set 1 (by lia) l_lo]
      exact inv.C_zero
    · rw [sums_set 1 (by lia) l_lo]
      exact inv.sums_zero
    · intro j low high
      by_cases last : (j : Int) = l
      · rw [cap, last, C_new, C_set l l_lo (Int.le_refl _), ← last, ← available_l, last]
        lia
      · rw [cap, C_set _ (by lia) (by lia), C_set _ (by lia) (by lia)]
        exact inv.caps j low (by simp only; lia)
    · intro j high
      by_cases last : (j : Int) = l
      · rw [last, sums_new, previous, show j = l.toNat by lia, step]
      · rw [sums_set _ (by lia) (by lia)]
        exact inv.prefixes j (by simp only; lia)
    · rw [C_new, sums_new]
      lia

theorem CapLoop.finish {old_C C C' old_sums sums sums' : List Int} {n k : Int} {v w mu : List Int} {r : Int}
    {l_next l_iter : Int × Int × Unit} (inv : CapLoop old_C C old_sums sums n k v w mu r l_next l_iter)
    (filled : Filled C' sums' n k v mu (l_next.1 + 1)) (C_len : C'.length = C.length)
    (sums_len : sums'.length = sums.length) (last : l_next.2.1 = l_iter.2.1) :
    CapOutput old_C C' old_sums sums' n k v mu r := by
  have level : l_next.1 = r := by
    have state := inv.state
    have stop := inv.stop
    lia
  rw [level] at filled
  exact ⟨C_len.trans inv.C_len, sums_len.trans inv.sums_len, filled.C_zero,
    fun j low high => filled.caps j low (by have := inv.input.r_lo; lia), filled.table⟩

theorem CapLoop.next {old_C C C' old_sums sums sums' : List Int} {n k : Int} {v w mu : List Int} {r : Int}
    {l_next l_iter : Int × Int × Unit} (inv : CapLoop old_C C old_sums sums n k v w mu r l_next l_iter)
    (filled : Filled C' sums' n k v mu (l_next.1 + 1)) (C_len : C'.length = C.length)
    (sums_len : sums'.length = sums.length) (more : ¬l_next.2.1 = l_iter.2.1) :
    CapLoop old_C C' old_sums sums' n k v w mu r (l_next.2.1 + 1, l_next.2.1 + 1, ()) l_iter := by
  have state := inv.state
  have stop := inv.stop
  have l_lo := inv.l_lo
  have l_hi := inv.l_hi
  rw [state]
  exact ⟨inv.input, C_len.trans inv.C_len, sums_len.trans inv.sums_len, filled.C_zero, filled.sums_zero,
    by simp only; lia, by simp only; lia, rfl, stop, filled.caps, filled.prefixes, filled.counts⟩

theorem CapInput.start {C sums : List Int} {n k : Int} {v w mu : List Int} {r : Int}
    (input : CapInput C sums n k v w mu r) (nonempty : ¬max r 0 < 1) :
    CapLoop C C sums sums n k v w mu r (1, 1, ()) (1, max r 0, ()) := by
  have positive : 1 ≤ r := by grind
  refine ⟨input, rfl, rfl, input.C_zero, input.sums_zero, Int.le_refl 1, positive, rfl, by simp only; grind,
    fun j low high => by simp only at high; lia, fun j high => ?_, ?_⟩
  · simp only at high
    have zero : j = 0 := by lia
    rw [zero, availablePrefix_zero]
    exact input.sums_zero
  · simp only
    rw [input.C_zero, input.sums_zero]
    exact Int.le_refl 0

theorem CapInput.empty {C sums : List Int} {n k : Int} {v w mu : List Int} {r : Int}
    (input : CapInput C sums n k v w mu r) (none : max r 0 < 1) : CapOutput C C sums sums n k v mu r := by
  have zero : r = 0 := by have := input.r_lo; grind
  refine ⟨rfl, rfl, input.C_zero, fun j low high => ?_, input.sums_zero, fun j low high => ?_⟩ <;>
    (rw [zero] at high; simp at high; lia)

theorem _capacities__vec_i64__vec_i64__i64__i64__vec_i64__vec_i64__vec_i64__i64!.proof :
    _capacities__vec_i64__vec_i64__i64__i64__vec_i64__vec_i64__vec_i64__i64!.Obligations := by
  vjl_vc
  case «_capacities__vec_i64__vec_i64__i64__i64__vec_i64__vec_i64__vec_i64__i64!.entry.post()» =>
    exact CapInput.empty pre (by assumption)
  case «_capacities__vec_i64__vec_i64__i64__i64__vec_i64__vec_i64__vec_i64__i64!.entry.inv.loop1» =>
    exact CapInput.start pre (by assumption)
  all_goals
    have max := i64_max
    have min := i64_min
    have state := inv.state
    have stop := inv.stop
    have l_lo := inv.l_lo
    have l_hi := inv.l_hi
    have same := inv.input.same
  all_goals first
    | (have small : n.tdiv v⟦l_next.1⟧ < Min.min mu⟦l_next.1⟧ k := by assumption
       obtain ⟨indices, division, sizes, filled⟩ :=
         inv.step (c := n.tdiv v⟦l_next.1⟧) (Int.min_eq_right (Int.le_of_lt small)).symm)
    | (have large : ¬n.tdiv v⟦l_next.1⟧ < Min.min mu⟦l_next.1⟧ k := by assumption
       obtain ⟨indices, division, sizes, filled⟩ :=
         inv.step (c := Min.min mu⟦l_next.1⟧ k) (Int.min_eq_left (Int.not_lt.mp large)).symm)
    | obtain ⟨indices, division, sizes, filled⟩ := inv.step rfl
  all_goals
    have C_low := (C_elems _ (Vjl.idx_mem (show 1 ≤ l_next.1 by vjl_lia) (by vjl_lia))).1
    simp only [IntTy.InRange] at C_low C_len n_range
  all_goals first
    | exact inv.finish filled (List.length_set ..) (List.length_set ..) (by assumption)
    | exact inv.next filled (List.length_set ..) (List.length_set ..) (by assumption)
    | (apply Measure.lt_of_lt_after [] (left := []) (right := []); lia)
    | vjl_lia

theorem input_cap {minsums C w : List Int} {k : Int} (input : MinInput minsums C w k) (l : Int) (positive : 1 ≤ l)
    (inside : l ≤ (C.length : Int) - 1) : C⟦l⟧ ≤ C⟦l + 1⟧ := by
  have nonneg := input.levels.cap_nonneg l.toNat (by lia) (by lia)
  rw [cap, Int.toNat_of_nonneg (by lia)] at nonneg
  lia

theorem prefixSum_level (w C : List Int) (l : Int) (positive : 1 ≤ l) :
    prefixSum w C l.toNat = prefixSum w C (l.toNat - 1) + (C⟦l + 1⟧ - C⟦l⟧) * w⟦l⟧ := by
  have unfold : prefixSum w C (l.toNat - 1 + 1) =
      prefixSum w C (l.toNat - 1) + cap C (l.toNat - 1 + 1) * w⟦((l.toNat - 1 + 1 : Nat) : Int)⟧ := rfl
  rw [show l.toNat - 1 + 1 = l.toNat by lia, cap, Int.toNat_of_nonneg (by lia)] at unfold
  exact unfold

theorem prefixSum_mono {w C : List Int} {r : Nat} (D : Levels w C r) (i j : Nat) (order : i ≤ j) (level : j ≤ r) :
    prefixSum w C i ≤ prefixSum w C j := by
  induction j with
  | zero =>
    have zero : i = 0 := by lia
    rw [zero]
    exact Int.le_refl _
  | succ j ih =>
    by_cases last : i = j + 1
    · rw [last]
      exact Int.le_refl _
    · have previous := ih (by lia) (by lia)
      have product := Int.mul_nonneg (D.cap_nonneg (j + 1) (by lia) level) (Int.le_of_lt (D.w_pos (j + 1) (by lia) level))
      have unfold : prefixSum w C (j + 1) = prefixSum w C j + cap C (j + 1) * w⟦((j + 1 : Nat) : Int)⟧ := rfl
      lia

theorem MinInput.empty {minsums C w : List Int} {k : Int} (input : MinInput minsums C w k) (none : max k 0 < 1)
    (nonempty : 1 ≤ (minsums.length : Int)) :
    (minsums.set (Int.toNat 0) 0).length = minsums.length ∧
      MinTable w C (C.length - 1) k (minsums.set (Int.toNat 0) 0) := by
  refine ⟨List.length_set .., ?_, fun t low high => ?_⟩
  · rw [Vjl.idx_set, ite_eq_left (by simp), ite_eq_left (by simp only [Int.toNat_zero]; lia)]
  · have := input.k_lo
    grind

theorem MinInput.start {minsums C w : List Int} {k : Int} (input : MinInput minsums C w k) (some : ¬max k 0 < 1)
    (nonempty : 1 ≤ (minsums.length : Int)) :
    MinLoop minsums (minsums.set (Int.toNat 0) 0) C w k 1 (1, 1, ()) (1, max k 0, ()) := by
  have positive : 1 ≤ k := by grind
  have zero := input.levels.C_zero
  have capacity := input.capacity
  have levels : 1 ≤ (C.length : Int) - 1 := by
    by_cases single : (C.length : Int) = 1
    · rw [single, zero] at capacity
      lia
    · have := input.C_len
      lia
  have first : (minsums.set (Int.toNat 0) 0)⟦1⟧ = 0 := by
    rw [Vjl.idx_set, ite_eq_left (by simp), ite_eq_left (by simp only [Int.toNat_zero]; lia)]
  have next := C_nonneg input.levels (l := 1) (by lia)
  refine ⟨⟨input, List.length_set .., Int.le_refl 1, positive, Int.le_refl 1, levels, by lia, ?_, first,
    fun j low high => by lia, ?_⟩, rfl, by simp only; grind⟩
  · simp only [Int.sub_self]
    exact next
  · rw [first, zero]
    simp [prefixSum]

theorem MinInner.advance {old_minsums minsums C w : List Int} {k l t t_state : Int} {t_iter : Int × Int × Unit}
    (inv : MinInner old_minsums minsums C w k l t t_iter t_state) (short : C⟦l + 1⟧ < t) :
    MinInner old_minsums minsums C w k (l + 1) t t_iter t_state ∧ l + 1 ≤ (C.length : Int) - 1 := by
  have scan := inv.scan
  have l_lo := scan.l_lo
  have l_hi := scan.l_hi
  have capacity := scan.input.capacity
  have inside : l + 1 ≤ (C.length : Int) - 1 := by
    by_cases last : l = (C.length : Int) - 1
    · rw [last, show (C.length : Int) - 1 + 1 = C.length by lia] at short
      have := scan.t_hi
      lia
    · lia
  have reached : t - 1 = C⟦l + 1⟧ := by have := scan.ahead; lia
  have nonneg := input_cap scan.input (l + 1) (by lia) inside
  refine ⟨⟨⟨scan.input, scan.len, scan.t_lo, scan.t_hi, by lia, inside, short, by lia, scan.zero, scan.steps, ?_⟩,
    inv.state, inv.stop⟩, inside⟩
  rw [scan.closed, show (l + 1).toNat - 1 = l.toNat by lia, prefixSum_level w C l l_lo, reached]
  have vanish : (C⟦l + 1⟧ - C⟦l + 1⟧) * w⟦l + 1⟧ = 0 := by simp
  lia

theorem MinInner.store {old_minsums minsums C w : List Int} {k l t t_state : Int} {t_iter : Int × Int × Unit}
    (inv : MinInner old_minsums minsums C w k l t t_iter t_state) (enough : ¬C⟦l + 1⟧ < t) :
    (t + 1 ≤ minsums.length ∧ l ≤ w.length ∧ l + 1 ≤ C.length ∧ 0 ≤ minsums⟦t⟧ + w⟦l⟧ ∧
      minsums⟦t⟧ + w⟦l⟧ ≤ IntTy.i64.max) ∧
    ((minsums.set (t + 1 - 1).toNat (minsums⟦t⟧ + w⟦l⟧)).length = old_minsums.length) ∧
    (t_state = t_iter.2.1 → MinTable w C (C.length - 1) k (minsums.set (t + 1 - 1).toNat (minsums⟦t⟧ + w⟦l⟧))) ∧
    (¬t_state = t_iter.2.1 → MinLoop old_minsums (minsums.set (t + 1 - 1).toNat (minsums⟦t⟧ + w⟦l⟧)) C w k l
      (t_state + 1, t_state + 1, ()) t_iter) := by
  have scan := inv.scan
  have input := scan.input
  have l_lo := scan.l_lo
  have l_hi := scan.l_hi
  have t_lo := scan.t_lo
  have t_hi := scan.t_hi
  have state := inv.state
  have stop := inv.stop
  have length : (minsums.length : Int) = k + 1 := by rw [scan.len]; exact input.mins_len
  have level : l.toNat ≤ C.length - 1 := by lia
  have value := input.levels.w_pos l.toNat (by lia) level
  rw [Int.toNat_of_nonneg (by lia)] at value
  have total := prefixSum_mono input.levels l.toNat (C.length - 1) level (Nat.le_refl _)
  have start := prefixSum_mono input.levels 0 (l.toNat - 1) (by lia) (by lia)
  have unfold := prefixSum_level w C l l_lo
  have closed := scan.closed
  have behind := scan.behind
  have fits := input.fits
  have partial_lo := Int.mul_nonneg (show 0 ≤ t - 1 - C⟦l⟧ by lia) (Int.le_of_lt value)
  have partial_hi := Int.mul_le_mul_of_nonneg_right (show t - C⟦l⟧ ≤ C⟦l + 1⟧ - C⟦l⟧ by lia) (Int.le_of_lt value)
  have expand : (t - C⟦l⟧) * w⟦l⟧ = (t - 1 - C⟦l⟧) * w⟦l⟧ + w⟦l⟧ := by
    rw [show t - C⟦l⟧ = t - 1 - C⟦l⟧ + 1 by lia, Int.add_mul, Int.one_mul]
  have zero_prefix : prefixSum w C 0 = 0 := rfl
  have old : ∀ i : Int, 1 ≤ i → i ≤ t →
      (minsums.set (t + 1 - 1).toNat (minsums⟦t⟧ + w⟦l⟧))⟦i⟧ = minsums⟦i⟧ := by
    intro i low high
    rw [Vjl.idx_set, ite_eq_right (by lia)]
  have new : (minsums.set (t + 1 - 1).toNat (minsums⟦t⟧ + w⟦l⟧))⟦t + 1⟧ = minsums⟦t⟧ + w⟦l⟧ := by
    rw [Vjl.idx_set, ite_eq_left (by lia), ite_eq_left (by lia)]
  have steps : ∀ j : Int, 1 ≤ j → j < t + 1 → ∃ i : Nat, 1 ≤ i ∧ i ≤ C.length - 1 ∧ C⟦(i : Int)⟧ < j ∧
      j ≤ C⟦(i : Int) + 1⟧ ∧ (minsums.set (t + 1 - 1).toNat (minsums⟦t⟧ + w⟦l⟧))⟦j + 1⟧ =
        (minsums.set (t + 1 - 1).toNat (minsums⟦t⟧ + w⟦l⟧))⟦j⟧ + w⟦(i : Int)⟧ := by
    intro j low high
    by_cases last : j = t
    · refine ⟨l.toNat, by lia, level, ?_, ?_, ?_⟩
      · rw [Int.toNat_of_nonneg (by lia), last]
        exact behind
      · rw [Int.toNat_of_nonneg (by lia), last]
        lia
      · rw [Int.toNat_of_nonneg (by lia), last, new, old t t_lo (Int.le_refl _)]
    · obtain ⟨i, i_lo, i_hi, below, above, step⟩ := scan.steps j low (by lia)
      exact ⟨i, i_lo, i_hi, below, above, by rw [old _ (by lia) (by lia), old _ low (by lia)]; exact step⟩
  have first : (minsums.set (t + 1 - 1).toNat (minsums⟦t⟧ + w⟦l⟧))⟦1⟧ = 0 := by
    rw [old 1 (Int.le_refl 1) t_lo]
    exact scan.zero
  refine ⟨⟨by lia, by have := input.w_len; lia, by lia, by lia, by lia⟩,
    (List.length_set ..).trans scan.len, fun last => ⟨first, fun j low high => steps j low (by lia)⟩, fun more => ?_⟩
  rw [state]
  refine ⟨⟨input, (List.length_set ..).trans scan.len, by simp only; lia, by simp only; lia, l_lo, l_hi,
    by simp only; lia, by simp only; lia, first, steps, ?_⟩, rfl, stop⟩
  simp only
  rw [new, closed, show t + 1 - 1 - C⟦l⟧ = t - C⟦l⟧ by lia, expand]
  lia

theorem _minsums__vec_i64__vec_i64__vec_i64__i64!.proof :
    _minsums__vec_i64__vec_i64__vec_i64__i64!.Obligations := by
  vjl_vc
  case «_minsums__vec_i64__vec_i64__vec_i64__i64!.entry.bounds.minsums[1]» =>
    have := pre.mins_len
    have := pre.k_lo
    constructor <;> lia
  case «_minsums__vec_i64__vec_i64__vec_i64__i64!.entry.post()» =>
    exact MinInput.empty pre (by assumption) (by assumption)
  case «_minsums__vec_i64__vec_i64__vec_i64__i64!.entry.inv.loop1» =>
    exact MinInput.start pre (by assumption) (by assumption)
  case «_minsums__vec_i64__vec_i64__vec_i64__i64!.loop1.inv.loop2» =>
    exact ⟨inv.scan, inv.state, inv.stop⟩
  case «_minsums__vec_i64__vec_i64__vec_i64__i64!.loop1.measure.loop2» =>
    have := inv.scan.l_lo
    exact Measure.lt_of_lt_after [0, _] (by lia)
  all_goals
    have hi64 := i64_max
    have lo64 := i64_min
    have l_lo := inv.scan.l_lo
    have l_hi := inv.scan.l_hi
    have t_lo := inv.scan.t_lo
    have t_hi := inv.scan.t_hi
    have state := inv.state
    have stop := inv.stop
    simp only [IntTy.InRange] at C_len k_range
  all_goals first
    | (have short : C⟦l + 1⟧ < t := by assumption
       obtain ⟨next, inside⟩ := inv.advance short
       first
       | exact next
       | (apply Measure.lt_of_lt_after [0, _]; lia)
       | lia)
    | (have enough : ¬C⟦l + 1⟧ < t := by assumption
       obtain ⟨sizes, length, finish, continue_⟩ := inv.store enough
       first
       | (have stored := ‹res = minsums⟦t⟧ + w⟦l⟧›
          subst stored
          exact ⟨length, finish ‹t_state = t_iter.2.1›⟩)
       | (have stored := ‹res = minsums⟦t⟧ + w⟦l⟧›
          subst stored
          exact continue_ ‹¬t_state = t_iter.2.1›)
       | (apply Measure.lt_of_lt_after [0]; lia)
       | lia)
    | vjl_lia

end Partitions
