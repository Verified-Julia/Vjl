/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.ActionSpec
import Orbmod2.Matrices

open Vjl

namespace Orbmod2.Algorithm

structure PackCursor (gens iter : List (List Int)) (g : List Int) (n k j pos : Int)
    (packed : List Int) : Prop where
  dimension_eq : n = dimension gens
  iter_eq : iter = gens
  gen_lo : 1 ≤ k
  gen_hi : k ≤ gens.length
  matrix_eq : g = gens⟦k⟧
  capacity : (packed.length : Int) = n * gens.length
  position : pos = (k - 1) * n + j
  filled : PackedPrefix gens n packed (pos - 1)

structure PackColumn (gens iter : List (List Int)) (g : List Int) (n k j pos : Int)
    (packed : List Int) (state first last : Int) : Prop extends PackCursor gens iter g n k j pos packed where
  column_lo : 1 ≤ j
  column_hi : j ≤ n
  column_state : state = j
  column_first : first = 1
  column_last : last = n

structure PackRow (gens iter : List (List Int)) (g : List Int) (n k j pos : Int)
    (packed : List Int) (jstate jfirst jlast i state first last x : Int) : Prop
    extends PackColumn gens iter g n k j pos packed jstate jfirst jlast where
  row_lo : 1 ≤ i
  row_hi : i ≤ n
  row_state : state = i
  row_first : first = 1
  row_last : last = n
  bits : x = columnPrefix g n (j-1) (i-1).toNat

theorem pack_address {n k j count : Int} (hn : 0 ≤ n) (hk : 1 ≤ k) (hcount : k ≤ count)
    (hj : 1 ≤ j) (hnj : j ≤ n) : 1 ≤ (k-1)*n+j ∧ (k-1)*n+j ≤ n*count := by
  have lo := mul_nonneg (by lia : 0 ≤ k-1) hn
  have hi := mul_le_mul_of_nonneg_right hcount hn
  rw [Int.mul_comm n count]
  constructor
  · lia
  · calc
      _ ≤ (k-1)*n+n := by lia
      _ = k*n := by simp [sub_mul]
      _ ≤ count*n := hi

theorem packing_size_fits {n : Int} {gens : List (List Int)} (hn : 0 ≤ n)
    (fit : max 1 n * gens.length < IntTy.i64.max) :
    0 ≤ n * gens.length ∧ n * gens.length < IntTy.i64.max := by
  have count : (0 : Int) ≤ gens.length := Int.natCast_nonneg _
  exact ⟨mul_nonneg hn count,
    lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right 1 n) count) fit⟩

theorem packing_count_fits {n : Int} {gens : List (List Int)}
    (fit : max 1 n * gens.length < IntTy.i64.max) : (gens.length : Int) < IntTy.i64.max := by
  have h := mul_le_mul_of_nonneg_right (le_max_left 1 n) (Int.natCast_nonneg gens.length)
  simpa only [one_mul] using lt_of_le_of_lt h fit

theorem packing_matrix_encoding {g : List Int} {n : Int} (lo : 0 ≤ n) (hi : n ≤ 63)
    (rows : g⟦1⟧ = n) (cols : g⟦2⟧ = n) (size : (g.length : Int) = 2+n*n) :
    Specs.matrix_encoding g := by
  have square := mul_nonneg lo lo
  have top : (63 : Int) ≤ IntTy.i64.max := by decide
  unfold Specs.matrix_encoding
  rw [rows, cols, size]
  repeat' constructor
  all_goals lia

theorem pack_index_order {n k k' j j' : Int} (hn : 0 ≤ n) (hk : k < k') (hj : j < n)
    (hj' : 0 ≤ j') : (k-1)*n+j+1 < (k'-1)*n+j'+1 := by
  have h := mul_le_mul_of_nonneg_right (by lia : k ≤ k'-1) hn
  have start : (k-1)*n+n = k*n := by simp [sub_mul]
  lia

theorem PackedPrefix.empty (gens : List (List Int)) (cols : List Int) {n : Int} (hn : 0 ≤ n) :
    PackedPrefix gens n cols 0 := by
  intro k j hk _ hj _ impossible
  have := mul_nonneg (by lia : 0 ≤ k-1) hn
  lia

theorem PackedPrefix.store {gens : List (List Int)} {cols : List Int} {n k j pos : Int}
    (hn : 0 ≤ n) (hk : 1 ≤ k) (hk' : k ≤ gens.length) (hj : 0 ≤ j) (hj' : j < n)
    (addr : pos = (k-1)*n+j+1) (size : (cols.length : Int) = n*gens.length)
    (before : PackedPrefix gens n cols (pos-1)) :
    PackedPrefix gens n cols⟦pos ↦ columnPrefix gens⟦k⟧ n j n.toNat⟧ pos := by
  obtain ⟨plo, phi⟩ := pack_address hn hk hk' (j := j+1) (by lia) (by lia)
  have pfit : (pos-1).toNat < cols.length := by lia
  intro k' j' hlo hhi jlo jhi seen
  obtain ⟨lower, _⟩ := pack_address hn hlo hhi (j := j'+1) (by lia) (by lia)
  rw [idx_set]
  by_cases same : (k'-1)*n+j'+1 = pos
  · have eqk : k' = k := by
      rcases lt_trichotomy k' k with h | h | h
      · have := pack_index_order hn h jhi hj
        lia
      · exact h
      · have := pack_index_order hn h hj' jlo
        lia
    subst k'
    have eqj : j' = j := by lia
    subst j'
    rw [same, if_pos rfl, if_pos pfit]
  · rw [if_neg (by lia)]
    exact before k' j' hlo hhi jlo jhi (by lia)

theorem column_bit_step {g : List Int} {n j i : Int} (lo : 1 ≤ i) (hi : i ≤ 63) :
    IntTy.u64.wrap (BitOp.apply .u64 .or (columnPrefix g n (j-1) (i-1).toNat)
      (IntTy.u64.wrap (BitOp.apply .u64 .shl ((Packing.odd (entry g n (i-1) (j-1))).toNat : Int)
        (IntTy.u64.wrap (i-1))))) = columnPrefix g n (j-1) i.toNat := by
  let coordinate := fun r : Nat => Packing.odd (entry g n r (j-1))
  have step := append_coordinate coordinate (k := (i-1).toNat) (by lia)
  simpa only [columnPrefix, coordinate, show ((i-1).toNat : Int) = i-1 by lia,
    show (i-1).toNat+1 = i.toNat by lia] using step

end Orbmod2.Algorithm
