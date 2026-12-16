/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Invariants

open Vjl Vjl.Logic

namespace Orbmod2.Algorithm

theorem _mod2_bit__type_u64__Nemo_ZZRingElem__inbounds.proof :
    _mod2_bit__type_u64__Nemo_ZZRingElem__inbounds.Obligations := by
  vjl_auto2
  all_goals
    change _ = ((Packing.odd x).toNat : Int)
    have converted : res = Packing.odd x := by assumption
    cases h : Packing.odd x <;> simp_all

theorem _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.entry.proof :
    _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.entry.Obligations := by
  vjl_auto2
  all_goals
    try unfold Obl
    have nonemptyLength : (1 : Int) ≤ gens.length := by
      cases gens <;> simp_all
    obtain ⟨rows, cols, size⟩ := shape gens⟦1⟧ (Vjl.idx_mem (by decide) nonemptyLength)
    have encoded := packing_matrix_encoding dimension_lo dimension_hi rows cols size
    obtain ⟨spaceLo, spaceHi⟩ := packing_size_fits dimension_lo count_fits
    have intLo : IntTy.i64.min ≤ 0 := by decide
    change _ ≤ (IntTy.i64.max - 2) / 8 at packed_fits
    subst_vars
    first
      | exact encoded
      | exact PackedPrefix.empty _ _ (by simpa only [dimension] using dimension_lo)
      | simpa only [Int.toNat_of_nonneg (by simpa only [dimension] using spaceLo)] using
          congrArg (fun z : Nat => (z : Int))
            (show junk.length = (gens⟦1⟧⟦1⟧ * (gens.length : Int)).toNat from ‹_›)
      | solve | unfold dimension at *; first | (constructor <;> lia) | lia

theorem _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.loop1.proof :
    _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.loop1.Obligations := by
  vjl_auto2
  all_goals
    try unfold Obl
    obtain ⟨rows, cols, size⟩ := shape g_next.1 (by rw [matrix_eq]; exact Vjl.idx_mem gen_lo gen_hi)
    have encoded := packing_matrix_encoding dimension_lo dimension_hi rows cols size
    have countHi := packing_count_fits count_fits
    have intLo : IntTy.i64.min ≤ 0 := by decide
    have maxBound := le_max_left n (0 : Int)
    first
      | exact encoded
      | solve | lia
      | solve | rw [iter_eq] at *; constructor <;> lia
      | solve | rw [show n = 0 by lia] at position ⊢
      | exact ⟨capacity, fun k j _ _ hj hn _ => False.elim (by lia)⟩

theorem _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.loop2.proof :
    _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.loop2.Obligations := by
  vjl_auto2
  rfl

theorem _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.loop3.proof :
    _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix.loop3.Obligations := by
  vjl_auto2
  all_goals
    try unfold Obl
    have nlo : 0 ≤ n := by lia
    have nhi : n ≤ 63 := by lia
    obtain ⟨rows, cols, size⟩ := shape g (by rw [matrix_eq]; exact Vjl.idx_mem gen_lo gen_hi)
    rw [← dimension_eq] at rows cols size
    have encoded := packing_matrix_encoding nlo nhi rows cols size
    have matrixLength : 2 ≤ (g.length : Int) := by have := mul_nonneg nlo nlo; lia
    obtain ⟨addrLo, addrHi⟩ := pack_address nlo gen_lo gen_hi column_lo column_hi
    obtain ⟨_, spaceHi⟩ := packing_size_fits dimension_lo count_fits
    rw [← dimension_eq] at spaceHi
    have genHi := packing_count_fits count_fits
    have intLo : IntTy.i64.min ≤ 0 := by decide
    have nextAddress : (g_state-1-1)*n+n = (g_state-1)*n := by simp [sub_mul]
  all_goals first
    | exact encoded
    | solve | lia
    | solve | constructor <;> lia
    | solve | rw [iter_eq] at *; constructor <;> lia
    | solve | rw [position, show j = n by lia, nextAddress]; simp
    | skip
  all_goals
    have cell : res = ((Packing.odd (entry g n (i_next.1-1) (j-1))).toNat : Int) := by
      simp only [entry, sub_add_cancel, ← cols]
      grind only
    have step := column_bit_step (g := g) (n := n) (j := j) row_lo (by lia)
    rw [← bits, ← cell] at step
    rw [step]
    first
      | solve | rw [show i_next.2.1 + 1 - 1 = i_next.1 by lia]
      | skip
  all_goals
    have lastRow : i_next.1 = n := by lia
    have update := PackedPrefix.store (k := g_state-1) (j := j-1) nlo gen_lo gen_hi
      (by lia) (by lia) (by lia) capacity filled
    rw [← matrix_eq] at update
    rw [lastRow]
    first
      | simpa only [Int.add_sub_cancel] using update
      | have stopped : ¬(1 ≤ g_state ∧ g_state ≤ (g_iter.length : Int)) := by assumption
        rw [iter_eq] at stopped
        have lastGen : g_state-1 = gens.length := by lia
        have endPos : pos = n*gens.length := by
          rw [position, show j = n by lia, lastGen, sub_mul, one_mul, sub_add_cancel, mul_comm]
        exact ⟨by simpa only [List.length_set] using capacity,
          by simpa only [List.length_set, capacity, ← endPos] using update⟩

namespace _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix

theorem proof : Obligations :=
  of_segments entry.proof loop1.proof loop2.proof loop3.proof

end _pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix

end Orbmod2.Algorithm
