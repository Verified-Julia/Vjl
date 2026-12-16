/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith

namespace Numerical

def RelativeError (tolerance reference estimate : ℝ) : Prop :=
  |estimate - reference| ≤ tolerance * |reference|

namespace RelativeError

variable {ε reference estimate : ℝ}

theorem scale (h : RelativeError ε reference estimate) (c : ℝ) :
    RelativeError ε (c * reference) (c * estimate) := by
  unfold RelativeError at *
  rw [← mul_sub, abs_mul, abs_mul, mul_left_comm ε]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg c)

theorem magnitude (h : RelativeError ε reference estimate) :
    |reference| * (1 - ε) ≤ |estimate| ∧ |estimate| ≤ |reference| * (1 + ε) := by
  have distance := abs_le.mp ((abs_abs_sub_abs_le_abs_sub estimate reference).trans h)
  constructor <;> linarith only [distance.1, distance.2]

theorem negative_iff (h : RelativeError ε reference estimate) (small : ε < 1)
    (nonzero : reference ≠ 0) : estimate < 0 ↔ reference < 0 := by
  obtain ⟨below, above⟩ := abs_le.mp h
  rcases lt_or_gt_of_ne nonzero with negative | positive
  · rw [abs_of_neg negative] at above
    have := mul_pos_of_neg_of_neg negative (sub_neg.mpr small)
    exact iff_of_true (by linarith) negative
  · rw [abs_of_pos positive] at below
    have := mul_pos positive (sub_pos.mpr small)
    exact iff_of_false (by linarith) positive.not_gt

theorem of_enclosure {lo hi : ℝ} (nonnegative : 0 ≤ reference) (low : lo ≤ reference)
    (high : reference ≤ hi) (tolerance : ε ∈ Set.Icc 0 1)
    (left : (1 - ε) * hi ≤ estimate) (right : estimate ≤ (1 + ε) * lo) :
    RelativeError ε reference estimate := by
  rw [RelativeError, abs_of_nonneg nonnegative, abs_le]
  have lower := (mul_le_mul_of_nonneg_left high (sub_nonneg.mpr tolerance.2)).trans left
  have upper := right.trans (mul_le_mul_of_nonneg_left low (by linarith [tolerance.1]))
  constructor <;> linarith only [lower, upper]

end RelativeError
end Numerical
