/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Program

open Vjl Vjl.Logic

namespace Partitions

theorem cap_cast (C : List Int) (l : Int) (nonnegative : 0 ≤ l) : cap C l.toNat = C⟦l + 1⟧ - C⟦l⟧ := by
  rw [cap, Int.toNat_of_nonneg nonnegative]

theorem MaxLoop.step {C w : List Int} {l t m l_2 t_2 : Int} (inv : MaxLoop C w l t m l_2 t_2) (positive : 0 < t_2)
    (elements : ∀ x ∈ C, IntTy.i64.InRange x) :
    1 ≤ l_2 ∧ 0 ≤ C⟦l_2⟧ ∧ C⟦l_2⟧ ≤ C⟦l_2 + 1⟧ ∧ C⟦l_2 + 1⟧ ≤ IntTy.i64.max ∧
      0 ≤ min (C⟦l_2 + 1⟧ - C⟦l_2⟧) t_2 * w⟦l_2⟧ ∧ min (C⟦l_2 + 1⟧ - C⟦l_2⟧) t_2 * w⟦l_2⟧ ≤ IntTy.i64.max ∧
      0 ≤ t_2 - min (C⟦l_2 + 1⟧ - C⟦l_2⟧) t_2 ∧
      MaxLoop C w l t (m + min (C⟦l_2 + 1⟧ - C⟦l_2⟧) t_2 * w⟦l_2⟧) (l_2 - 1)
        (t_2 - min (C⟦l_2 + 1⟧ - C⟦l_2⟧) t_2) := by
  have max := i64_max
  have level : 1 ≤ l_2 := by
    by_cases low : l_2 < 1
    · have zero : l_2 = 0 := by have := inv.cur_lo; lia
      have bound := inv.capacity
      rw [zero] at bound
      have := inv.input.levels.C_zero
      simp only [Int.zero_add] at bound
      lia
    · lia
  have cur_lo := inv.cur_lo
  have cur_hi := inv.cur_hi
  have l_lo := inv.input.l_lo
  have index : 1 ≤ l_2.toNat ∧ l_2.toNat ≤ l.toNat := by lia
  have capacity := cap_cast C l_2 cur_lo
  have cap_lo := inv.input.levels.cap_nonneg l_2.toNat index.1 index.2
  have value := inv.input.levels.w_pos l_2.toNat index.1 index.2
  have product := inv.input.product l_2.toNat index.1 index.2
  rw [Int.toNat_of_nonneg cur_lo] at value product
  rw [capacity] at cap_lo product
  have below : 0 ≤ C⟦l_2⟧ := by
    have nonneg := C_nonneg inv.input.levels (l := l_2.toNat - 1) (by lia)
    rwa [show ((l_2.toNat - 1 : Nat) : Int) + 1 = l_2 by lia] at nonneg
  have above : C⟦l_2 + 1⟧ ≤ IntTy.i64.max :=
    (elements _ (Vjl.idx_mem (by lia) (by have := inv.input.l_C; lia))).2
  have unfold := MaxS_succ w C (l_2.toNat - 1) positive
  rw [show l_2.toNat - 1 + 1 = l_2.toNat by lia, capacity, Int.toNat_of_nonneg cur_lo] at unfold
  have total := inv.total
  have capacity_t := inv.capacity
  generalize available_eq : C⟦l_2 + 1⟧ - C⟦l_2⟧ = available at *
  have count_lo : 0 ≤ min available t_2 := by grind
  have count_hi : min available t_2 ≤ available := by grind
  have count_t : min available t_2 ≤ t_2 := by grind
  have count_cases : min available t_2 = available ∨ min available t_2 = t_2 := by grind
  have product_lo := Int.mul_nonneg count_lo (Int.le_of_lt value)
  have product_hi := Int.mul_le_mul_of_nonneg_right count_hi (Int.le_of_lt value)
  generalize min available t_2 = count at *
  generalize count * w⟦l_2⟧ = term at *
  refine ⟨level, below, by lia, above, product_lo, by lia, by lia, ?_⟩
  refine ⟨inv.input, by lia, by lia, ?_, ?_, by have := inv.m_lo; lia, ?_⟩
  · rw [show l_2 - 1 + 1 = l_2 by lia]
    rcases count_cases with full | all <;> lia
  · rw [show (l_2 - 1).toNat = l_2.toNat - 1 by lia]
    lia
  · have := inv.m_hi
    rw [max] at *
    lia

theorem _max_sum_capped__vec_i64__vec_i64__i64__i64__type_i128.proof :
    _max_sum_capped__vec_i64__vec_i64__i64__i64__type_i128.Obligations := by
  vjl_vc
  all_goals try (
    have positive : 0 < t_2 := by assumption
    obtain ⟨level, below, order, above, term_lo, term_hi, rest_lo, next⟩ := inv.step positive C_elems
    have max := i64_max
    have min := i64_min
    have max128 := i128_max
    have min128 := i128_min
    have m_lo := inv.m_lo
    have m_hi := inv.m_hi
    have small := inv.input.l_small
    have cur_hi := inv.cur_hi
    have l_C := inv.input.l_C
    have l_w := inv.input.l_w
    first
    | (subst_vars; exact next)
    | (apply Measure.lt_of_lt_after [] (left := []) (right := []); lia)
    | (simp only [IntTy.InRange]; rw [max] at *; lia)
    | (rw [max] at *; lia)
    | (constructor <;> (rw [max] at *; lia)))
  case «_max_sum_capped__vec_i64__vec_i64__i64__i64__type_i128.entry.inv.loop1» =>
    exact ⟨pre, pre.l_lo, Int.le_refl _, pre.capacity, by simp, Int.le_refl _, by simp⟩
  case «_max_sum_capped__vec_i64__vec_i64__i64__i64__type_i128.loop1.post(m)» =>
    have total := inv.total
    rw [MaxS_nonpos w C l_2.toNat (by lia)] at total
    lia

theorem _max_sum_capped__vec_i64__vec_i64__i64__i64__type_i64__inbounds.proof :
    _max_sum_capped__vec_i64__vec_i64__i64__i64__type_i64__inbounds.Obligations := by
  vjl_vc
  all_goals contradiction

theorem _capped_level__vec_i64__vec_i64__i64__i64__i128.proof :
    _capped_level__vec_i64__vec_i64__i64__i64__i128.Obligations := by
  vjl_vc
  all_goals first
    | contradiction
    | (have max := i64_max
       have min := i64_min
       simp only [IntTy.InRange] at *
       first | lia | (constructor <;> lia))

theorem sum_table_nonneg {w C sums : List Int} {r : Nat} (D : Levels w C r) (T : SumTable w C r sums) (j : Nat)
    (level : j ≤ r) : 0 ≤ sums⟦(j : Int) + 1⟧ := by
  have mono := sums_mono D T 0 j (by lia) level
  have zero := T.1
  simp only [Int.natCast_zero, Int.zero_add] at mono
  lia

theorem SumInput.facts {C w sums : List Int} {capped l t p : Int} (input : SumInput C w sums capped l t)
    (nonzero : ¬t = 0) (p_lo : 0 ≤ p) (p_hi : p ≤ l) (below : p = 0 ∨ C⟦p⟧ ≤ C⟦l + 1⟧ - t)
    (above : p = l ∨ C⟦l + 1⟧ - t < C⟦p + 1⟧) :
    1 ≤ p ∧ C⟦p⟧ ≤ C⟦l + 1⟧ - t ∧ C⟦l + 1⟧ - t < C⟦p + 1⟧ ∧ 0 ≤ sums⟦p + 1⟧ ∧ sums⟦p + 1⟧ ≤ sums⟦l + 1⟧ ∧
      sums⟦l + 1⟧ ≤ IntTy.i64.max ∧ 0 ≤ (C⟦p + 1⟧ - (C⟦l + 1⟧ - t)) * w⟦p⟧ ∧
      sums⟦l + 1⟧ - sums⟦p + 1⟧ + (C⟦p + 1⟧ - (C⟦l + 1⟧ - t)) * w⟦p⟧ = MaxS w C l.toNat t ∧
      MaxS w C l.toNat t ≤ sums⟦l + 1⟧ := by
  have l_lo := input.l_lo
  have l_hi := input.l_hi
  have t_lo := input.t_lo
  have t_hi := input.t_hi
  have zero := input.levels.C_zero
  have positive : 1 ≤ p := by
    by_cases none : p = 0
    · rw [none] at above
      simp only [Int.zero_add] at above
      rcases above with first | less
      · rw [← first] at t_hi
        simp only [Int.zero_add] at t_hi
        lia
      · lia
    · lia
  have lower : C⟦p⟧ ≤ C⟦l + 1⟧ - t := by
    rcases below with none | lower
    · lia
    · exact lower
  have upper : C⟦l + 1⟧ - t < C⟦p + 1⟧ := by
    rcases above with last | upper
    · rw [last]
      lia
    · exact upper
  have level : l.toNat ≤ C.length - 1 := by lia
  have index : p.toNat ≤ l.toNat := by lia
  have closed := MaxS_closed input.levels input.table p.toNat l.toNat (by lia) index level
    (by rw [Int.toNat_of_nonneg p_lo, Int.toNat_of_nonneg l_lo]; exact lower)
    (by rw [Int.toNat_of_nonneg p_lo, Int.toNat_of_nonneg l_lo]; exact upper)
  have bounded := MaxS_le_sums input.levels input.table level t
  have mono := sums_mono input.levels input.table p.toNat l.toNat index level
  have total := sums_mono input.levels input.table l.toNat (C.length - 1) level (Nat.le_refl _)
  have nonneg := sum_table_nonneg input.levels input.table p.toNat (by lia)
  have value := input.levels.w_pos p.toNat (by lia) (by lia)
  have fits := input.fits
  rw [Int.toNat_of_nonneg p_lo, Int.toNat_of_nonneg l_lo] at closed
  rw [Int.toNat_of_nonneg l_lo] at bounded
  rw [Int.toNat_of_nonneg p_lo, Int.toNat_of_nonneg l_lo] at mono
  rw [Int.toNat_of_nonneg l_lo, show ((C.length - 1 : Nat) : Int) + 1 = C.length by have := input.C_len; lia] at total
  rw [Int.toNat_of_nonneg p_lo] at nonneg value
  have product := Int.mul_nonneg (show 0 ≤ C⟦p + 1⟧ - (C⟦l + 1⟧ - t) by lia) (Int.le_of_lt value)
  exact ⟨positive, lower, upper, nonneg, mono, by lia, product, closed.symm, bounded⟩

theorem _max_sum__vec_i64__vec_i64__vec_i64__i64__i64__i64__inbounds.proof :
    _max_sum__vec_i64__vec_i64__vec_i64__i64__i64__i64__inbounds.Obligations := by
  vjl_vc
  all_goals
    have max := i64_max
    have min := i64_min
    have l_lo := pre.l_lo
    have l_hi := pre.l_hi
    have t_lo := pre.t_lo
    have t_hi := pre.t_hi
    have capped_eq := pre.capped_eq
    have capped_small := pre.capped_small
    have sums_len := pre.sums_len
    have w_len := pre.w_len
    have top := (C_elems _ (Vjl.idx_mem (show 1 ≤ l + 1 by vjl_lia) (by vjl_lia))).2
  all_goals try (
    have nonzero : ¬t = 0 := by assumption
    have p_lo : 0 ≤ res := by assumption
    have p_hi : res ≤ l := by assumption
    have below : res = 0 ∨ C⟦res⟧ ≤ C⟦l + 1⟧ - t := by assumption
    have above : res = l ∨ C⟦l + 1⟧ - t < C⟦res + 1⟧ := by assumption
    obtain ⟨positive, lower, upper, nonneg, mono, fits, product, closed, bounded⟩ :=
      pre.facts nonzero p_lo p_hi below above
    have top_p := (C_elems _ (Vjl.idx_mem (show 1 ≤ res + 1 by vjl_lia) (by vjl_lia))).2)
  all_goals first
    | (subst_vars; rw [MaxS_nonpos w C l.toNat (Int.le_refl 0)])
    | lia

end Partitions
