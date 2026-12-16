/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.PGZTrial
import ReedSolomon.PGZLocator
import ReedSolomon.Program

open Polynomial Vjl Vjl.Logic ReedSolomon.PGZ

namespace ReedSolomon

private theorem allocation_bound {i : Int} (hi : i ≤ 127*128) :
    i ≤ (IntTy.i64.max-2)/1 ∧ i ≤ (IntTy.i64.max-1)/1 :=
  ⟨hi.trans (by decide), hi.trans (by decide)⟩

macro "trial_sizes " d:ident s:ident : tactic => `(tactic|
  (obtain ⟨⟨bound_s, even_s⟩, d_lo, two_d⟩ := (show TrialInput $s $d from by assumption)
   have d_hi : $d ≤ 127 := by lia
   have area_hi := matrix_cells_bound (by lia : 0 ≤ $d) d_hi
   have area_lo : 0 ≤ $d * ($d+1) := mul_nonneg (by lia) (by lia)
   have ⟨area_safe, area_fits⟩ := allocation_bound area_hi
   have ⟨width_safe, width_fits⟩ := allocation_bound (i := $d+1) (by lia)))

theorem rs_pgz_try.entry.proof : rs_pgz_try.entry.Obligations := by
  vjl_auto2
  all_goals trial_sizes degree syndromes
  case «rs_pgz_try.entry.inv.loop1.shape» =>
    refine ⟨by lia, by lia, ?_⟩
    rw [List.length_replicate, Int.toNat_of_nonneg (by positivity)]
  case «rs_pgz_try.entry.inv.loop1.built» =>
    intro r j rlo _ jlo _ h
    rcases h with _ | ⟨_,_⟩ <;> lia
  all_goals first
    | apply matrix_index_fits <;> lia
    | lia

theorem rs_pgz_try.loop1.proof : rs_pgz_try.loop1.Obligations := by
  vjl_auto2
  all_goals trial_sizes degree syndromes
  case «rs_pgz_try.loop1.overflow.mul(i,width)» =>
    rw [stride]
    exact matrix_offset_range lower (by lia) (by lia)
  case «rs_pgz_try.loop1.post().success» =>
    have eq := (built.finish (by lia) (by lia)).1
    rw [← eq, ← success]
    simp [Obl, List.length_eq_zero_iff.mp (by assumption : res.length = 0)]
  case «rs_pgz_try.loop1.inv.loop3.shape» =>
    have len := size (List.length_pos_iff.mp (by lia))
    exact ⟨shape.1, shape.2.1, by rw [len, shape.2.2]⟩
  case «rs_pgz_try.loop1.inv.loop3.regular» =>
    rw [← (built.finish (by lia) (by lia)).1, ← success]
    exact List.length_pos_iff.mp (by lia)
  case «rs_pgz_try.loop1.inv.loop3.solves» =>
    have ⟨matrix_eq, rhs_eq⟩ := built.finish (by lia) (by lia)
    rw [← matrix_eq, ← rhs_eq]
    exact solution (List.length_pos_iff.mp (by lia))
  case «rs_pgz_try.loop1.inv.loop3.normalized» =>
    rw [bytePolynomial_set (by simp; lia)]
    rfl
  all_goals simp only [Obl]
  all_goals lia

theorem rs_pgz_try.loop2.proof : rs_pgz_try.loop2.Obligations := by
  vjl_auto2
  all_goals trial_sizes degree syndromes
  all_goals have len := shape.2.2
  case «rs_pgz_try.loop2.inv.loop2.built» =>
    rw [offset, stride]
    exact matrix_prefix_write shape.2.2 row_lo row_hi lower (by lia) rfl built
  case «rs_pgz_try.loop2.inv.loop1.built» =>
    have end_col : j = degree+1 := by lia
    subst j
    rw [offset, stride]
    apply matrix_prefix_next (by lia : degree+1 < degree+1+1)
    apply matrix_prefix_write shape.2.2 row_lo row_hi (by lia) (by lia) _ built
    rw [show i+(degree+1)-1 = i+degree by lia]
  case «rs_pgz_try.loop2.inv.loop2.shape» =>
    simpa [MatrixShape] using shape
  case «rs_pgz_try.loop2.inv.loop1.shape» =>
    simpa [MatrixShape] using shape
  all_goals rw [offset, stride] at *
  all_goals first
    | exact matrix_index_range row_lo row_hi (by lia) (by lia) (by lia)
    | exact ⟨(matrix_index row_lo row_hi (by lia) (by lia)).1,
        (matrix_index row_lo row_hi (by lia) (by lia)).2.trans (by lia)⟩
    | apply matrix_index_fits <;> lia
    | lia

theorem rs_pgz_try.loop3.proof : rs_pgz_try.loop3.Obligations := by
  vjl_auto2
  all_goals trial_sizes degree syndromes
  case «rs_pgz_try.loop3.post(locator).solution» =>
    intro _ v hv q
    exact reversed_solution ⟨input,stride,shape,regular,solves,size,normalized,lower,upper,built⟩
      (by lia) v hv q
  case «rs_pgz_try.loop3.post(locator).success» =>
    exact ⟨fun _ => regular, fun _ => List.length_pos_iff.mp (by lia)⟩
  case «rs_pgz_try.loop3.inv.loop3.normalized» =>
    rw [iset_add_one, bytePolynomial_set (by lia), if_neg (by lia)]
    exact normalized
  case «rs_pgz_try.loop3.inv.loop3.built» =>
    intro l lo hi
    rw [iset_add_one, bytePolynomial_set (by lia)]
    split
    · have eq : l = j := by lia
      rw [eq]
    · exact built l lo (by lia)
  all_goals have ⟨idx_lo, idx_hi⟩ := reversed_bound stride lower (by lia)
  all_goals have len := shape.2.2
  all_goals first | apply matrix_index_fits <;> lia | exact ⟨idx_lo, by lia⟩

theorem rs_pgz_locator.proof : rs_pgz_locator.Obligations := by
  vjl_auto2
  case «rs_pgz_locator.loop1.pre.rs_pgz_try» => exact ⟨input, by lia, upper⟩
  all_goals have h : Search syndromes degree := ⟨input,lower,upper,remaining⟩
  case «rs_pgz_locator.loop1.post(1).correct» =>
    intro e
    exact (h.exhausted (by lia)).correct (e := e)
  all_goals have a : Attempt syndromes res degree := ⟨success,size,normalized,solution⟩
  case «rs_pgz_locator.loop1.inv.loop1.remaining» =>
    have empty : res = [] := List.length_eq_zero_iff.mp (by lia)
    intro e
    exact (h.advance (by lia) (empty ▸ a)).remaining (e := e)
  all_goals have ok : res ≠ [] := List.length_pos_iff.mp (by lia)
  case «rs_pgz_locator.loop1.post(res).size» => exact (h.found a ok).size
  case «rs_pgz_locator.loop1.post(res).correct» =>
    intro e
    exact (h.found a ok).correct (e := e)

end ReedSolomon
