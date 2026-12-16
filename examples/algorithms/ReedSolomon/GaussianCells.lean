/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.GaussSpecs

open Vjl

namespace ReedSolomon

theorem matrix_cells_bound {n : Int} (lo : 0 ≤ n) (hi : n ≤ 127) : n * (n+1) ≤ 127*128 :=
  calc n * (n+1) ≤ 127 * 128 := mul_le_mul hi (by lia) (by lia) (by decide)
       _ = _ := by decide

theorem matrix_index_fits {i : Int} (lo : 0 ≤ i) (hi : i ≤ 127 * 128) : IntTy.i64.InRange i :=
  ⟨le_trans (by decide : IntTy.i64.min ≤ 0) lo, hi.trans (by decide)⟩

theorem matrix_index {n r j : Int} (rlo : 1 ≤ r) (rhi : r ≤ n) (jlo : 1 ≤ j) (jhi : j ≤ n+1) :
    1 ≤ (r-1)*(n+1)+j ∧ (r-1)*(n+1)+j ≤ n*(n+1) := by
  have pos : 0 ≤ (r-1)*(n+1) := mul_nonneg (by lia) (by lia)
  have last : (r-1)*(n+1) ≤ (n-1)*(n+1) :=
    mul_le_mul_of_nonneg_right (by lia) (by lia)
  constructor <;> nlinarith

theorem matrix_offset_range {n r : Int} (lo : 1 ≤ r) (hi : r ≤ n) (bound : n ≤ 127) :
    IntTy.i64.InRange ((r-1)*(n+1)) := by
  have size := matrix_cells_bound (by lia : 0 ≤ n) bound
  have ⟨first, last⟩ := matrix_index lo hi (by decide : (1 : Int) ≤ 1) (by lia)
  apply matrix_index_fits <;> lia

theorem matrix_index_range {n r j : Int} (rlo : 1 ≤ r) (rhi : r ≤ n) (jlo : 1 ≤ j)
    (jhi : j ≤ n+1) (bound : n ≤ 127) : IntTy.i64.InRange ((r-1)*(n+1)+j) := by
  have size := matrix_cells_bound (by lia : 0 ≤ n) bound
  have ⟨first,last⟩ := matrix_index rlo rhi jlo jhi
  apply matrix_index_fits <;> lia

theorem matrix_index_before {n r t j k : Int} (rn : r < t) (w : 0 ≤ n+1)
    (hi : j ≤ n+1) (lo : 1 ≤ k) : (r-1)*(n+1)+j < (t-1)*(n+1)+k := by
  have gap := mul_le_mul_of_nonneg_right (show r ≤ t-1 by lia) w
  nlinarith

theorem augmented_nat_cell (xs : List Int) {n : ℕ} (i : Fin n) (j : Fin (n+1)) :
    augmented n xs i j = Cell xs n ((i.val : Int)+1) ((j.val : Int)+1) := by
  have offset : (↑(i.val*(n+1)+j.val) : Int) =
      ((i.val : Int)+1-1)*(n+1)+((j.val : Int)+1)-1 := by push_cast; ring
  unfold augmented Cell idx
  rw [← offset, Int.toNat_natCast]
  rfl

theorem augmented_cell (xs : List Int) {n : Int} (hn : 0 ≤ n)
    (i : Fin n.toNat) (j : Fin (n.toNat+1)) :
    augmented n.toNat xs i j = Cell xs n ((i.val : Int)+1) ((j.val : Int)+1) := by
  simpa only [Int.toNat_of_nonneg hn] using augmented_nat_cell xs i j

theorem matrix_prefix_write {xs : List Int} {n row j value : Int} {wanted : Int → Int → GF256}
    (length_eq : (xs.length : Int) = n*(n+1)) (rlo : 1 ≤ row) (rhi : row ≤ n) (jlo : 1 ≤ j) (jhi : j ≤ n+1)
    (actual : ofInt value = wanted row j) (before : MatrixPrefix xs n row j wanted) :
    MatrixPrefix xs⟦(row-1)*(n+1)+j ↦ value⟧ n row (j+1) wanted := by
  intro r k hr hrn hk hkn earlier
  have ⟨lo, hi⟩ := matrix_index rlo rhi jlo jhi
  have fit : ((row-1)*(n+1)+j-1).toNat < xs.length := by lia
  by_cases same : r = row ∧ k = j
  · rcases same with ⟨rfl,rfl⟩
    simpa only [Cell, idx, List.getD_eq_getElem?_getD, List.getElem?_set_self fit, Option.getD_some] using actual
  · have prior : r < row ∨ r = row ∧ k < j := by
      rcases earlier with h | ⟨h,hk⟩
      · exact Or.inl h
      · exact Or.inr ⟨h,by by_contra! hh; exact same ⟨h,by lia⟩⟩
    have precedes : (r-1)*(n+1)+k < (row-1)*(n+1)+j := by
      rcases prior with rt | ⟨rfl,kj⟩
      · exact matrix_index_before rt (by lia) hkn jlo
      · lia
    have nonnegative := (matrix_index hr hrn hk hkn).1
    have ne : ((row-1)*(n+1)+j-1).toNat ≠ ((r-1)*(n+1)+k-1).toNat := by lia
    simpa only [Cell, idx, List.getD_eq_getElem?_getD, List.getElem?_set_ne ne] using
      before r k hr hrn hk hkn prior

theorem matrix_prefix_next {xs : List Int} {n row j : Int} {wanted : Int → Int → GF256}
    (past : n+1 < j) (before : MatrixPrefix xs n row j wanted) :
    MatrixPrefix xs n (row+1) 1 wanted := by
  intro r k hlo hhi klo khi done
  apply before r k hlo hhi klo khi
  rcases done with rt | ⟨eq,lt⟩
  · by_cases eq : r = row
    · exact Or.inr ⟨eq,by lia⟩
    · exact Or.inl (by lia)
  · lia

end ReedSolomon
