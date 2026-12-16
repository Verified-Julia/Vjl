/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.MainFacts
import Partitions.Tables


open Partitions.Specs renaming is_partition.value → isPartition

open Vjl Vjl.Logic

namespace Partitions

local notation "lengthLimit" => (1152921504606846974 : Int)

variable {n k r capped M : Int} {v mu C sums minsums junk x : List Int} {p : List Int} {res : Bool}

structure Admitted (n k : Int) (v mu : List Int) : Prop where
  values : valuesInput v mu
  n_lo : 0 ≤ n
  k_lo : 0 ≤ k
  k_small : k ≤ lengthLimit
  v_small : (v.length : Int) ≤ lengthLimit
  fit : availableSum n k v mu ≤ IntTy.i64.max

theorem entry_contract (req : in_partitions.requires p n k v mu) : Admitted n k v mu := by
  unfold in_partitions.requires at req
  replace req : Specs.valid_input n k v mu ∧
      n * (v.length : Int) ≤ IntTy.i64.max := req
  obtain ⟨⟨values, n_lo, ⟨k_lo, k_hi⟩, v_hi⟩, product⟩ := req
  replace values : valuesInput v mu := values
  have bound := availableSum_le values n_lo k_lo
  exact ⟨values, n_lo, k_lo, by lia, by lia, by lia⟩

theorem entry_search (lib : lib_Base_Sort_searchsortedlast__vec_i64__i64.ensures v n r) :
    (0 ≤ r ∧ r ≤ v.length) ∧ (∀ i ∈ irange 1 r, v⟦i⟧ ≤ n) ∧ ∀ i ∈ irange (r + 1) v.length, v⟦i⟧ > n := by
  unfold lib_Base_Sort_searchsortedlast__vec_i64__i64.ensures at lib
  exact lib

theorem entry_search_input (req : in_partitions.requires p n k v mu) : lib_Base_Sort_searchsortedlast__vec_i64__i64.requires v n := by
  unfold lib_Base_Sort_searchsortedlast__vec_i64__i64.requires
  intro i inside
  have step := (entry_contract req).values.2.1 i inside
  exact Int.le_of_lt step

theorem entry_alloc {size : Int} (low : 0 ≤ size) (high : size ≤ lengthLimit + 1) :
    IntTy.i64.InRange size ∧ size ≤ (IntTy.i64.max - 2) / 8 ∧ 0 ≤ size := by
  have max := i64_max
  have min := i64_min
  rw [max]
  refine ⟨⟨?_, ?_⟩, ?_, low⟩ <;> lia

theorem entry_level_alloc (req : in_partitions.requires p n k v mu) (lib : lib_Base_Sort_searchsortedlast__vec_i64__i64.ensures v n r) :
    IntTy.i64.InRange (r + 1) ∧ r + 1 ≤ (IntTy.i64.max - 2) / 8 ∧ 0 ≤ r + 1 := by
  have v_small : (v.length : Int) ≤ lengthLimit := (entry_contract req).v_small
  have found : 0 ≤ r ∧ r ≤ v.length := (entry_search lib).1
  exact entry_alloc (by lia) (by lia)

theorem entry_mins_alloc (req : in_partitions.requires p n k v mu) :
    IntTy.i64.InRange (k + 1) ∧ k + 1 ≤ (IntTy.i64.max - 2) / 8 ∧ 0 ≤ k + 1 := by
  have k_lo : 0 ≤ k := (entry_contract req).k_lo
  have k_small : k ≤ lengthLimit := (entry_contract req).k_small
  exact entry_alloc (by lia) (by lia)

theorem entry_row_alloc (req : in_partitions.requires p n k v mu) :
    k ≤ (IntTy.i64.max - 2) / 8 ∧ 0 ≤ k := by
  have k_lo : 0 ≤ k := (entry_contract req).k_lo
  have k_small : k ≤ lengthLimit := (entry_contract req).k_small
  exact (entry_alloc (size := k) (by lia) (by lia)).2

theorem entry_stack_alloc (req : in_partitions.requires p n k v mu) (lib : lib_Base_Sort_searchsortedlast__vec_i64__i64.ensures v n r) :
    min k r ≤ (IntTy.i64.max - 2) / 8 ∧ 0 ≤ min k r := by
  have k_lo : 0 ≤ k := (entry_contract req).k_lo
  have k_small : k ≤ lengthLimit := (entry_contract req).k_small
  have r_lo : 0 ≤ r := (entry_search lib).1.1
  have high : min k r ≤ lengthLimit + 1 := Int.le_trans (Int.min_le_left k r) (by lia)
  exact (entry_alloc (Int.le_min.mpr ⟨k_lo, r_lo⟩) high).2

theorem entry_zeros_first (m : Nat) : (List.replicate m (0 : Int))⟦1⟧ = 0 := by
  cases m <;> simp [idx]

theorem entry_cap_input (req : in_partitions.requires p n k v mu) (lib : lib_Base_Sort_searchsortedlast__vec_i64__i64.ensures v n r) :
    CapInput (List.replicate (r + 1).toNat 0) (List.replicate (r + 1).toNat 0) n k v v mu r := by
  have contract := entry_contract req
  have found := entry_search lib
  have r_lo : 0 ≤ r := found.1.1
  have length : ((List.replicate (r + 1).toNat (0 : Int)).length : Int) = r + 1 := by
    rw [List.length_replicate]
    lia
  exact
    { same := rfl
      values := contract.values
      n_lo := contract.n_lo
      k_lo := contract.k_lo
      r_lo := found.1.1
      r_hi := found.1.2
      C_len := length
      sums_len := length
      C_zero := entry_zeros_first _
      sums_zero := entry_zeros_first _
      small := fun j low high => found.2.1 j (mem_irange.mpr ⟨low, high⟩)
      fit := contract.fit }

structure Prepared (n k : Int) (v mu : List Int) (r : Int) (C sums : List Int) : Prop where
  reference : Input n k v mu r.toNat C
  r_lo : 0 ≤ r
  r_hi : r ≤ v.length
  r_small : r ≤ lengthLimit
  k_small : k ≤ lengthLimit
  C_len : (C.length : Int) = r + 1
  sums_len : sums.length = C.length
  table : SumTable v C r.toNat sums
  fit : availableSum n k v mu ≤ IntTy.i64.max
  n_range : IntTy.i64.InRange n

theorem prepared (req : in_partitions.requires p n k v mu) (lib : lib_Base_Sort_searchsortedlast__vec_i64__i64.ensures v n r)
    (cap : CapOutput (List.replicate (r + 1).toNat 0) C (List.replicate (r + 1).toNat 0) sums n k v mu r)
    (n_range : IntTy.i64.InRange n) : Prepared n k v mu r C sums := by
  have contract := entry_contract req
  have found := entry_search lib
  have values := contract.values
  have fit := contract.fit
  have n_lo := contract.n_lo
  have k_lo := contract.k_lo
  have k_small := contract.k_small
  have v_small := contract.v_small
  have r_lo : 0 ≤ r := found.1.1
  have r_hi : r ≤ v.length := found.1.2
  have small : ∀ j : Int, 1 ≤ j → j ≤ r → v⟦j⟧ ≤ n := fun j low high =>
    found.2.1 j (mem_irange.mpr ⟨low, high⟩)
  have large : ∀ j : Int, r < j → j ≤ v.length → n < v⟦j⟧ := fun j low high =>
    found.2.2 j (mem_irange.mpr ⟨by lia, high⟩)
  have C_len := cap.C_len
  have sums_len := cap.sums_len
  rw [List.length_replicate] at C_len sums_len
  clear contract found req lib
  exact
    { reference :=
        { n_nonneg := n_lo
          k_nonneg := k_lo
          values := values
          r_le := by lia
          small := fun j low high => small j low (by lia)
          large := fun j low high => large j (by lia) high
          C_zero := cap.C_zero
          caps := cap.caps }
      r_lo := r_lo
      r_hi := r_hi
      r_small := by lia
      k_small := k_small
      C_len := by lia
      sums_len := by lia
      table := cap.table
      fit := fit
      n_range := n_range }

namespace Prepared

theorem level (P : Prepared n k v mu r C sums) : C.length - 1 = r.toNat := by
  have C_len := P.C_len
  have r_lo := P.r_lo
  lia

theorem last (P : Prepared n k v mu r C sums) : C⟦(C.length : Int)⟧ = C⟦((r.toNat : Nat) : Int) + 1⟧ := by
  have C_len := P.C_len
  have r_lo := P.r_lo
  rw [show ((r.toNat : Nat) : Int) + 1 = (C.length : Int) by lia]

theorem nonempty (P : Prepared n k v mu r C sums) : 1 ≤ (C.length : Int) ∧ (C.length : Int) ≤ C.length := by
  have C_len := P.C_len
  have r_lo := P.r_lo
  exact ⟨by lia, Int.le_refl _⟩

theorem meets (P : Prepared n k v mu r C sums) (p : List Int) :
    in_partitions.ensures p n k v mu (decide (p ∈ Lst v C (C.length - 1) k n)) := by
  unfold in_partitions.ensures
  have same := P.reference.values.1
  have h : Specs.is_partition.value.ok p n k v mu ∧
      decide (p ∈ Lst v C (C.length - 1) k n) = isPartition p n k v mu := by
    refine ⟨partition_ok same p, ?_⟩
    rw [P.level, Bool.eq_iff_iff, decide_eq_true_iff, good_iff same p]
    exact P.reference.good_iff p
  exact h

theorem short (P : Prepared n k v mu r C sums) (p : List Int) (exceeds : C⟦(C.length : Int)⟧ < k) :
    in_partitions.ensures p n k v mu false := by
  have listed := P.meets p
  rw [P.last] at exceeds
  rw [P.level, Lst_capacity P.reference.levels (Nat.le_refl _) n exceeds] at listed
  simpa using listed

theorem unreachable (P : Prepared n k v mu r C sums) (p : List Int) (none : k = 0) (positive : ¬n = 0) :
    in_partitions.ensures p n k v mu false := by
  have listed := P.meets p
  rw [none, Lst_zero, ite_eq_right positive] at listed
  rw [none]
  simpa using listed

theorem beyond (P : Prepared n k v mu r C sums) (p : List Int) (largest : M = MaxS v C r.toNat k) (exceeds : M < n) :
    in_partitions.ensures p n k v mu false := by
  have listed := P.meets p
  rw [largest] at exceeds
  rw [P.level, Lst_upper P.reference.levels (Nat.le_refl _) exceeds] at listed
  simpa using listed

theorem max_input (P : Prepared n k v mu r C sums) (enough : ¬C⟦(C.length : Int)⟧ < k) : MaxInput C v r k := by
  have C_len := P.C_len
  have r_lo := P.r_lo
  have last := P.last
  rw [Int.toNat_of_nonneg r_lo] at last
  exact
    { l_lo := r_lo
      l_C := by lia
      l_w := P.r_hi
      l_small := P.r_small
      levels := P.reference.levels
      capacity := by lia
      product := fun j low high =>
        Int.le_trans (P.reference.cap_mul_le j low high) P.n_range.2 }

theorem capped_input (P : Prepared n k v mu r C sums) (largest : M = MaxS v C r.toNat k) :
    M ≤ IntTy.i64.max ∧ r ≤ lengthLimit := by
  have bound := MaxS_le_sums P.reference.levels P.table (Nat.le_refl _) k
  have total := P.reference.sums_eq P.table r.toNat (Nat.le_refl _)
  have r_lo := P.r_lo
  have r_hi := P.r_hi
  have whole := availablePrefix_le (n := n) (k := k) P.reference.values P.reference.n_nonneg P.reference.k_nonneg
    r.toNat (by lia)
  have fit := P.fit
  exact ⟨by lia, P.r_small⟩

theorem prefix_eq (P : Prepared n k v mu r C sums) (j : Nat) (level : j ≤ r.toNat) :
    prefixSum v C j = sums⟦(j : Int) + 1⟧ := by
  induction j with
  | zero => simpa [prefixSum] using P.table.1.symm
  | succ j ih =>
    have step := P.table.2 (j + 1) (by lia) level
    have previous := ih (by lia)
    have unfold : prefixSum v C (j + 1) = prefixSum v C j + cap C (j + 1) * v⟦((j + 1 : Nat) : Int)⟧ := rfl
    rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by lia] at step unfold ⊢
    lia

theorem sums_fit (P : Prepared n k v mu r C sums) : sums⟦(C.length : Int)⟧ ≤ IntTy.i64.max := by
  have total := P.reference.sums_eq P.table r.toNat (Nat.le_refl _)
  have r_lo := P.r_lo
  have r_hi := P.r_hi
  have C_len := P.C_len
  have whole := availablePrefix_le (n := n) (k := k) P.reference.values P.reference.n_nonneg P.reference.k_nonneg
    r.toNat (by lia)
  have fit := P.fit
  rw [show (C.length : Int) = ((r.toNat : Nat) : Int) + 1 by lia]
  lia

theorem min_input (P : Prepared n k v mu r C sums) (enough : ¬C⟦(C.length : Int)⟧ < k)
    (length : junk.length = (k + 1).toNat) : MinInput junk C v k := by
  have C_len := P.C_len
  have r_lo := P.r_lo
  have r_hi := P.r_hi
  have r_small := P.r_small
  have k_lo := P.reference.k_nonneg
  have fits := P.sums_fit
  have closed := P.prefix_eq r.toNat (Nat.le_refl _)
  exact
    { k_lo := k_lo
      mins_len := by lia
      C_len := by lia
      C_small := by lia
      w_len := by lia
      levels := by
        rw [P.level]
        exact P.reference.levels
      capacity := by lia
      fits := by
        rw [P.level, closed, show ((r.toNat : Nat) : Int) + 1 = (C.length : Int) by lia]
        exact fits }

theorem search_input (P : Prepared n k v mu r C sums) (settled : k = 0 → n = 0) (level : capped = r + 1)
    (same : minsums.length = junk.length) (length : junk.length = (k + 1).toNat)
    (minT : MinTable v C (C.length - 1) k minsums) (row : x.length = k.toNat) :
    SearchInput x v (List.replicate (min k r).toNat 0) (List.replicate (min k r).toNat 0) n C sums minsums capped
      v := by
  have C_len := P.C_len
  have r_lo := P.r_lo
  have r_hi := P.r_hi
  have r_small := P.r_small
  have k_lo := P.reference.k_nonneg
  have row_eq : (x.length : Int) = k := by lia
  have stack :
      ((List.replicate (min k r).toNat (0 : Int)).length : Int) = min (x.length : Int) ((C.length : Int) - 1) := by
    rw [List.length_replicate, row_eq, show (C.length : Int) - 1 = r by lia]
    grind
  exact
    { same := rfl
      tables :=
        { capped_eq := by lia
          capped_small := by lia
          C_len := by lia
          w_len := by lia
          sums_len := P.sums_len
          mins_len := by lia
          levels := by
            rw [P.level]
            exact P.reference.levels
          sumT := by
            rw [P.level]
            exact P.table
          minT := by
            rw [row_eq]
            exact minT
          fits := P.sums_fit
          cap_pos := fun positive j low high =>
            P.reference.cap_pos (by lia) j low (by have := P.level; lia) }
      lev_len := stack
      cnt_len := rfl
      n_lo := P.reference.n_nonneg
      settled := fun empty => settled (by lia) }

theorem result (P : Prepared n k v mu r C sums) (row : x.length = k.toNat)
    (found : res = decide (p ∈ Lst v C (C.length - 1) (x.length : Int) n)) : in_partitions.ensures p n k v mu res := by
  have k_lo := P.reference.k_nonneg
  rw [found, show (x.length : Int) = k by lia]
  exact P.meets p

end Prepared

end Partitions
