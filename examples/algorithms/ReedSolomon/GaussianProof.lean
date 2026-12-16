/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Program
import ReedSolomon.GaussianReduction

open Vjl Vjl.Logic

namespace ReedSolomon

private theorem index_checked {xs : List Int} {n r j : Int} (hlen : (xs.length : Int) = n*(n+1))
    (rlo : 1 ≤ r) (rhi : r ≤ n) (jlo : 1 ≤ j) (jhi : j ≤ n+1) :
    1 ≤ (r-1)*(n+1)+j ∧ (r-1)*(n+1)+j ≤ xs.length := by
  rw [hlen]
  exact matrix_index rlo rhi jlo jhi

private theorem decoded_zero (xs : List Int) (h : ByteWord xs) (i : Int) :
    ofInt xs⟦i⟧ = 0 ↔ xs⟦i⟧ = 0 := by
  simpa only [ofInt_zero] using ofInt_inj (readByte_fits h i) (by decide : IntTy.u8.InRange 0)

macro "rs_matrix_arith " n:ident : tactic => `(tactic|
  (unfold Obl
   try simp only [PivotInput, MatrixShape] at *
   try casesm* _ ∧ _
   subst_vars
   try split_ifs
   all_goals first
     | apply matrix_offset_range <;> lia
     | apply matrix_index_range <;> lia
     | apply index_checked <;> lia
     | (have cap := matrix_cells_bound (n := $n) (by lia) (by lia)
        simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at *
        norm_num1 at * <;> lia)
     | (simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at *
        norm_num1 at * <;> lia)))

theorem rs_pivot_row.entry.proof : rs_pivot_row.entry.Obligations := by
  vjl_auto2
  rs_matrix_arith n

theorem rs_pivot_row.loop1.proof : rs_pivot_row.loop1.Obligations := by
  vjl_auto2
  all_goals try (solve | rs_matrix_arith n)
  case «rs_pivot_row.loop1.post(row).nonzero» =>
    intro _
    unfold Cell
    rw [ne_eq, decoded_zero matrix (by assumption), ← stride]
    assumption
  case «rs_pivot_row.loop1.inv.loop1.skipped» =>
    intro r lo hi
    by_cases earlier : r < row
    · exact skipped r lo earlier
    · have eq : r = row := by lia
      unfold Cell
      rw [decoded_zero matrix (by assumption), eq, ← stride]
      exact not_not.mp (by assumption)
  case «rs_pivot_row.loop1.post(0).zero» =>
    intro _ r lo hi
    exact skipped r lo (by lia)

theorem rs_eliminate.entry.proof : rs_eliminate.entry.Obligations := by
  vjl_auto2
  all_goals try (solve | rs_matrix_arith n)
  case «rs_eliminate.entry.inv.loop1.inverse_eq» =>
    unfold Obl
    subst_vars
    rw [fieldPow (readByte_fits (p := matrix) (by assumption) _), ofInt_toInt, gf_inv_eq_pow]
    rfl
  case «rs_eliminate.entry.inv.loop1.built» =>
    intro r j rlo _ jlo _ early
    rcases early with h | ⟨_, h⟩ <;> lia

theorem rs_eliminate.loop1.proof : rs_eliminate.loop1.Obligations := by
  vjl_auto2
  all_goals try (solve | rs_matrix_arith n)
  all_goals try (solve | simp_all only [Obl, if_pos])
  case «rs_eliminate.loop1.inv.loop2.2.scale_eq» =>
    unfold Obl
    subst res
    rw [if_neg (by assumption), if_pos (by assumption),
      fieldMul (readByte_fits (p := matrix) (by assumption) _) (by assumption), ofInt_toInt, stride]
    rfl
  case «rs_eliminate.loop1.inv.loop2.4.scale_eq» =>
    unfold Obl
    subst res
    rw [if_neg (by assumption), if_neg (by assumption),
      fieldMul (readByte_fits (p := matrix) (by assumption) _) (by assumption), ofInt_toInt, stride]
    rfl

theorem rs_eliminate.loop2.proof : rs_eliminate.loop2.Obligations := by
  vjl_auto2
  all_goals try (solve | rs_matrix_arith n)
  case «rs_eliminate.loop2.inv.loop1.built» =>
    exact matrix_prefix_next (by lia) built
  all_goals
    unfold Obl
    rw [base_eq, stride]
    apply matrix_prefix_write (size ▸ input.1.2.2) row_lo row_hi index_lo (by lia) _ built
    clear rs_inv_post
    subst_vars
    simp only [fieldXor, ofInt_toInt, fieldMul (by assumption) (readByte_fits (p := matrix) (by assumption) _)]
    simp_all only [reducedCell, Cell, if_pos, sub_eq_add_neg, gf_neg] <;> (split <;> simp_all)

theorem rs_reduce_system.entry.proof : rs_reduce_system.entry.Obligations := by
  vjl_auto2
  all_goals try (solve | rs_matrix_arith n)
  all_goals try (solve | rfl)
  case «rs_reduce_system.entry.inv.loop1.processed» =>
    intro _ lt
    exact (Nat.not_lt_zero _ lt).elim

theorem rs_reduce_system.loop1.proof : rs_reduce_system.loop1.Obligations := by
  vjl_auto2
  all_goals try (solve | rs_matrix_arith n)
  case «rs_reduce_system.loop1.post().success» =>
    have original : Reduction matrix reduced n col :=
      ⟨shape, size, column_lo, column_hi, ⟨regular, solutions⟩, processed⟩
    have singular := reduction_singular original (by assumption) (zero (by assumption))
    simp [Obl, singular]
  case «rs_reduce_system.loop1.post(reduced).success» =>
    exact (reduction_done ⟨shape, size, column_lo, column_hi, ⟨regular,solutions⟩, processed⟩ (by lia)).success
  case «rs_reduce_system.loop1.post(reduced).solution» =>
    exact (reduction_done ⟨shape, size, column_lo, column_hi, ⟨regular,solutions⟩, processed⟩ (by lia)).solution
  all_goals
    have step := reduction_step
      (show Reduction matrix reduced n col from ⟨shape, by assumption, column_lo, column_hi, ⟨regular,solutions⟩, processed⟩)
      (by assumption) (range.resolve_left (by assumption)) (nonzero (by assumption)) ⟨size,cells⟩
    first | exact step.equivalent.regular | exact step.equivalent.solutions | exact step.processed

end ReedSolomon
