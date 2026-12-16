/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gamma64.DomainContract
import Gamma64.DomainExecution

open Vjl Vjl.Logic GammaUnit

namespace Gamma64

theorem unit_meets_contract {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    gamma_unit_fixed.ensures p q (unitKernel p q) := by
  have qpos : (0 : ℝ) < q := by exact_mod_cast hq
  have pnonneg : (0 : ℝ) ≤ p := by exact_mod_cast hp
  have positive : (0 : ℝ) < 1 + (p : ℝ)/q := by positivity
  have defined : ∀ n : ℕ, 1 + (p : ℝ)/q ≠ -(n : ℝ) := fun n => by linarith [Nat.cast_nonneg (α := ℝ) n]
  refine ⟨by positivity, qpos.ne', ?_, by positivity, ?_⟩
  · simpa only [Int.cast_one] using defined
  · simpa only [decoded, fraction, scale, Int.cast_pow, Int.cast_ofNat, Int.cast_one] using kernel_error hp hpq hq

theorem reduced_meets_contract {k p q : Int} (req : gamma_reduced_ratio.requires k p q) :
    gamma_reduced_ratio.ensures k p q (reducedRatio k p q) := by
  obtain ⟨_, ⟨hp, hpq⟩, pole⟩ := req
  obtain ⟨den, rate⟩ := reduced_accuracy hp hpq pole
  have qpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by lia)
  have denpos : (0 : ℝ) < (reducedRatio k p q).2 := by exact_mod_cast den
  have regular := reduced_nonpole hp hpq pole
  unfold GammaUnit.fraction at rate regular
  norm_num [gamma_reduced_ratio.ensures, Contract.present, den, denpos.ne', qpos.ne', regular,
    Numerical.RelativeError] at rate ⊢
  linarith only [rate]

theorem rounded_meets_contract {num den : Int} (positive : 0 < den) :
    round_binary64.ensures num den (Binary64.Round.rounded num den) := by
  have certified := Binary64.Round.rounded_bound num den positive
  have denominator : (den : ℝ) ≠ 0 := by exact_mod_cast positive.ne'
  have unit_ne (k : ℕ) : (((2 : Int) ^ k : Int) : ℝ) ≠ 0 := by
    rw [Int.cast_pow, Int.cast_ofNat]
    positivity
  refine ⟨Bool.eq_false_iff.mp certified.notNaN, ?_, ?_,
    decide_eq_decide.mpr (certified.negative.trans (Binary64.Round.ratio_negative_iff positive))⟩
  · apply Bool.eq_iff_iff.mpr
    rw [decide_eq_true_iff, certified.finite, Binary64.Round.ratio_below_overflow positive, Binary64.Round.branch_abs]
  · by_cases hf : (Binary64.Round.rounded num den).isFinite = true
    · right
      refine ⟨hf, denominator, denominator, unit_ne 53, unit_ne 1075, ?_⟩
      simpa only [Int.cast_pow, Int.cast_ofNat, Int.cast_one] using certified.error hf
    · exact Or.inl hf

theorem verified : Claims := by
  vjl_verify [unit_meets_contract, reduced_meets_contract, rounded_meets_contract, gamma_meets_contract]

end Gamma64
