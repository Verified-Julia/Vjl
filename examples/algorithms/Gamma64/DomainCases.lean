/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gamma64.DomainModel
import Vjl.Proof.Float64

namespace Gamma64

open Vjl

def pole (x : Binary64) : Prop :=
  x.less (.zero false) = true ∧ (0 ≤ x.decompose.2.1 ∨ x.decompose.1.fmod (2^(-x.decompose.2.1).toNat) = 0)

private theorem floor_pole_iff {n d : Int} (nz : n ≠ 0) (hd : 0 < d) :
    n.fdiv d ≤ 0 ∧ n-n.fdiv d*d = 0 ↔ n < 0 ∧ d ∣ n := by
  constructor
  · intro ⟨le, rem⟩
    have nonpos : n ≤ 0 := by linarith [mul_nonpos_of_nonpos_of_nonneg le hd.le]
    exact ⟨lt_of_le_of_ne nonpos nz, Int.dvd_iff_emod_eq_zero.mpr ((remainder_eq n d hd).symm.trans rem)⟩
  · intro ⟨neg, dvd⟩
    rw [remainder_eq n d hd, Int.fdiv_eq_ediv_of_nonneg _ hd.le]
    exact ⟨(Int.ediv_neg_of_neg_of_pos neg hd).le, Int.dvd_iff_emod_eq_zero.mp dvd⟩

theorem pole_of_input (x : Binary64) (hf : x.isFinite = true) (hz : x.isZero = false) :
    let n := x.integerRatio.1
    let d := x.integerRatio.2
    pole x ↔ n.fdiv d ≤ 0 ∧ n-n.fdiv d*d = 0 := by
  obtain ⟨hm, sign, alternatives⟩ := x.decompose_nonzero hf hz
  have hd := (x.finite_ratio hf).denominator_pos
  have num : x.integerRatio.1 = (if 0 ≤ x.decompose.2.1 then (x.decompose.2.2 * x.decompose.1)*2^x.decompose.2.1.toNat else x.decompose.2.2 * x.decompose.1) := rfl
  have nz : x.integerRatio.1 ≠ 0 := by
    rw [num]
    split <;> rcases alternatives with s | s <;> simp [s, ne_of_gt hm]
  dsimp only
  rw [floor_pole_iff nz hd, pole, ← sign, num]
  by_cases e : 0 ≤ x.decompose.2.1
  · simp only [Binary64.integerRatio, e, ite_true, true_or, and_true, one_dvd]
    rcases alternatives with s | s <;> rw [s] <;> simp [hm, show (0:Int) < 2 ^ x.decompose.2.1.toNat by positivity]
  · simp only [Binary64.integerRatio, e, ite_false, false_or, ← Int.dvd_iff_fmod_eq_zero]
    rcases alternatives with s | s <;> rw [s] <;> simp [hm, hm.not_gt]

theorem eqIEEE_zero (x : Binary64) : x.eqIEEE (.zero false) = x.isZero := by
  by_cases hz : x.isZero = true
  · rw [Binary64.eq_zero_of_isZero hz]
    cases x.sign <;> decide
  · have different : x.toBits ≠ (Binary64.zero false).toBits := by
      intro eq
      have identical : x = .zero false := congrArg Binary64.mk eq
      subst x
      exact hz (by decide)
    simp [Binary64.eqIEEE, hz, different]

end Gamma64
