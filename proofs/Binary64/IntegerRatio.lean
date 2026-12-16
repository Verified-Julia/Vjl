/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Float64
import Mathlib.Tactic

namespace Vjl.Binary64

def integerRatio (x : Binary64) : Int × Int :=
  let (m, e, s) := x.decompose
  (if 0 ≤ e then s * m * 2^e.toNat else s * m,
   if 0 ≤ e then 1 else 2^(-e).toNat)

structure FiniteRatio (x : Binary64) : Prop where
  value : x.toRat = (x.integerRatio.1 : ℚ) / (x.integerRatio.2 : ℚ)
  denominator_pos : 0 < x.integerRatio.2
  denominator_bound : x.integerRatio.2 ≤ 2^1074
  exponent_bounds : -1074 ≤ x.decompose.2.1 ∧ x.decompose.2.1 ≤ 971

theorem finite_ratio (x : Binary64) (hf : x.isFinite = true) : FiniteRatio x := by
  have high := max_le (by decide : 1 ≤ 2046) (finite_fields hf).2.2
  have low := le_max_left 1 x.exponent
  have scale : -1074 ≤ x.scale ∧ x.scale ≤ 971 := by simp only [Binary64.scale]; constructor <;> lia
  by_cases nonnegative : 0 ≤ x.scale
  · have power : (2 : ℚ)^x.scale = 2^x.scale.toNat := by rw [← zpow_natCast, Int.toNat_of_nonneg nonnegative]
    constructor <;> simp [integerRatio, decompose_of_finite hf, Binary64.toRat, nonnegative, power,
      scale, show (1 : Int) ≤ 2^1074 by decide +kernel]
  · have power : (2 : ℚ)^x.scale = (2^(-x.scale).toNat)⁻¹ := by
      rw [← zpow_natCast, Int.toNat_of_nonneg (by lia : 0 ≤ -x.scale), zpow_neg, inv_inv]
    have bound : (2 : Int)^(-x.scale).toNat ≤ 2^1074 := pow_le_pow_right₀ (by decide) (by lia)
    constructor <;> simp [integerRatio, decompose_of_finite hf, Binary64.toRat, nonnegative, power,
      div_eq_mul_inv, bound, scale]

theorem decompose_nonzero (x : Binary64) (hf : x.isFinite = true) (hz : x.isZero = false) :
    0 < x.decompose.1 ∧ (x.decompose.2.2 = -1 ↔ x.less (.zero false) = true) ∧
    (x.decompose.2.2 = -1 ∨ x.decompose.2.2 = 1) := by
  have mag : 0 < x.magnitude := Nat.pos_of_ne_zero (by simpa [Binary64.isZero] using hz)
  have mant : 0 < x.significand := by
    unfold Binary64.significand
    split_ifs with e
    · have exp : x.exponent = 0 := by simpa using e
      have small : x.magnitude < Binary64.fractionSize := Nat.lt_of_div_eq_zero (by decide) exp
      simpa [Binary64.fraction, Nat.mod_eq_of_lt small] using mag
    · exact Nat.add_pos_left (by decide : 0 < Binary64.fractionSize) _
  have nan0 : (Binary64.zero false).isNaN = false := by decide
  have sign0 : (Binary64.zero false).sign = false := by decide
  have mag0 : (Binary64.zero false).magnitude = 0 := by decide
  cases hs : x.sign <;> simp [Binary64.decompose_of_finite hf, hs, Binary64.less, (Binary64.finite_fields hf).1, hz, nan0, sign0, mag0, mant]

end Vjl.Binary64
