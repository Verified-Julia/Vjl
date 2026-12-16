/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gamma64.UnitExponential

namespace GammaUnit

open Real

private noncomputable def invE : ℝ := (invENumerator : ℝ) / invEDenominator

private theorem normalized_prefactor (t : ℝ) :
    prefactor (1 + t) = 64 * exp (log 2 * t) ^ 6 / exp 1 ^ 64 := by
  have h64 : log 64 = 6 * log 2 := by rw [show (64 : ℝ) = 2 ^ 6 by norm_num, Real.log_pow]; norm_num
  have hpow : (64 : ℝ) ^ t = exp (log 2 * t) ^ 6 := by
    rw [Real.rpow_def_of_pos (by norm_num), h64, ← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  have he : exp 64 = exp 1 ^ 64 := by rw [← Real.exp_nat_mul]; norm_num
  rw [prefactor, Real.rpow_add (by norm_num : (0 : ℝ) < 64), Real.rpow_one, hpow, Real.exp_neg, he]
  ring

private theorem prefactor_le_one {s : ℝ} (hs : s ≤ 2) : prefactor s ≤ 1 := by
  have hpow := Real.rpow_le_rpow_of_exponent_le (x := (64 : ℝ)) (by norm_num) hs
  rw [show (2 : ℝ) = (2 : ℕ) by norm_num, Real.rpow_natCast] at hpow
  have he : (2 : ℝ) ^ 64 ≤ exp 64 := by
    calc (2 : ℝ) ^ 64 ≤ exp 1 ^ 64 := by gcongr; exact Real.exp_one_gt_two.le
      _ = exp 64 := by rw [← Real.exp_nat_mul]; norm_num
  rw [prefactor, Real.exp_neg, inv_mul_eq_div, div_le_one (exp_pos _)]
  exact hpow.trans ((by norm_num : (64 : ℝ)^2 ≤ 2^64).trans he)

private theorem inverse_exp_accuracy :
    1 - 1 / 10 ^ 20 ≤ exp 1 * invE ∧ exp 1 * invE ≤ 1 + 1 / 10 ^ 20 := by
  obtain ⟨hl, hu⟩ := abs_le.mp Real.exp_one_near_20
  norm_num [invE, invENumerator, invEDenominator] at hl hu ⊢
  constructor <;> linarith

private theorem accumulated_powers {u v : ℝ}
    (hu : 1 - 1 / 10 ^ 20 ≤ u ∧ u ≤ 1 + 1 / 10 ^ 20)
    (hv : 1 - 1 / 2 ^ 82 ≤ v ∧ v ≤ 1 + 1 / 2 ^ 82) :
    1 - 1 / 2 ^ 58 ≤ u ^ 64 * v ^ 6 ∧ u ^ 64 * v ^ 6 ≤ 1 + 1 / 2 ^ 58 := by
  have u0 : 0 ≤ u := (by norm_num : (0 : ℝ) ≤ 1 - 1 / 10 ^ 20).trans hu.1
  have v0 : 0 ≤ v := (by norm_num : (0 : ℝ) ≤ 1 - 1 / 2 ^ 82).trans hv.1
  constructor
  · calc (1 : ℝ) - 1 / 2 ^ 58 ≤ (1 - 1 / 10 ^ 20) ^ 64 * (1 - 1 / 2 ^ 82) ^ 6 := by norm_num
      _ ≤ u ^ 64 * v ^ 6 := mul_le_mul (pow_le_pow_left₀ (by norm_num) hu.1 _) (pow_le_pow_left₀ (by norm_num) hv.1 _) (by positivity) (by positivity)
  · calc u ^ 64 * v ^ 6 ≤ (1 + 1 / 10 ^ 20) ^ 64 * (1 + 1 / 2 ^ 82) ^ 6 := mul_le_mul (pow_le_pow_left₀ u0 hu.2 _) (pow_le_pow_left₀ v0 hv.2 _) (by positivity) (by positivity)
      _ ≤ 1 + 1 / 2 ^ 58 := by norm_num

private theorem rounded_prefactor {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    let b := decoded (fixedExp p q 31 0)
    let f := prefactor (1 + fraction p q)
    let w := 64 * invE ^ 64 * b ^ 6
    (1 - 1 / 2 ^ 58) * f ≤ w ∧ w ≤ (1 + 1 / 2 ^ 58) * f := by
  let b := decoded (fixedExp p q 31 0)
  let a := exp (log 2 * fraction p q)
  have ratio := accumulated_powers inverse_exp_accuracy (relative_exp_bounds hp hpq hq)
  let f := prefactor (1 + fraction p q)
  have f0 : 0 ≤ f := mul_nonneg (exp_pos _).le (Real.rpow_nonneg (by norm_num) _)
  have id : ((exp 1 * invE) ^ 64 * (b / a) ^ 6) * f = 64 * invE ^ 64 * b ^ 6 := by
    rw [show f = 64 * a ^ 6 / exp 1 ^ 64 from normalized_prefactor _]
    rw [mul_pow, div_pow]
    field_simp [show a ≠ 0 from (exp_pos _).ne', (exp_pos (1 : ℝ)).ne']
  exact ⟨(mul_le_mul_of_nonneg_right ratio.1 f0).trans_eq id, id.symm.trans_le (mul_le_mul_of_nonneg_right ratio.2 f0)⟩

set_option maxRecDepth 2048 in
private theorem final_floor (p q : Int) :
    let b := decoded (fixedExp p q 31 0)
    let z := decoded (fixedSeries p q 256 0)
    let w := 64 * invE ^ 64 * b ^ 6
    0 ≤ w * z - decoded (unitKernel p q) ∧ w * z - decoded (unitKernel p q) ≤ 1 / (scale : ℝ) := by
  let a : Int := 64 * invENumerator ^ 64 * fixedExp p q 31 0 ^ 6 * fixedSeries p q 256 0
  let b : Int := invEDenominator ^ 64 * scale ^ 6
  have hb : 0 < b := by decide +kernel
  have h := quotient_error a hb
  have eqn : ((a : ℝ) / b - (a.fdiv b : ℝ)) / scale =
      64 * invE ^ 64 * decoded (fixedExp p q 31 0) ^ 6 * decoded (fixedSeries p q 256 0) - decoded (unitKernel p q) := by
    change _ = _ - decoded (a.fdiv b)
    unfold decoded invE
    rw [sub_div]
    congr 1
    dsimp [a, b]
    push_cast
    ring
  dsimp only
  rw [← eqn]
  exact ⟨div_nonneg h.1 width_pos.le, div_le_div_of_nonneg_right h.2 width_pos.le⟩

theorem kernel_error {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    |decoded (unitKernel p q) - Gamma (1 + fraction p q)| ≤ 1 / 2 ^ 55 := by
  let s := 1 + fraction p q
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have hs : 1 ≤ s := le_add_of_nonneg_right (div_nonneg (by exact_mod_cast hp) hqR.le)
  have hs' : s ≤ 2 := by
    have ht : fraction p q ≤ 1 := (div_le_one hqR).mpr (by exact_mod_cast hpq)
    dsimp [s]; linarith
  let f := prefactor s
  let S := series s 256
  let z := decoded (fixedSeries p q 256 0)
  let w := 64 * invE ^ 64 * decoded (fixedExp p q 31 0) ^ 6
  have f0 : 0 ≤ f := mul_nonneg (exp_pos _).le (Real.rpow_nonneg (by norm_num) _)
  have f1 : f ≤ 1 := prefactor_le_one hs'
  have analytic := analytic_error hs hs'
  have rounded := series_rounding p q hp hq 256 0
  simp only [Nat.cast_zero, add_zero] at rounded
  have z0 : 0 ≤ z := rounded.1
  have zS : z ≤ S := rounded.2.1
  have ideal : f * S ≤ 1 := (sub_nonneg.mp analytic.1).trans (gamma_le_one hs hs')
  have fz : f * z ≤ 1 := (mul_le_mul_of_nonneg_left zS f0).trans ideal
  have floorLoss : f * (S-z) ≤ 65 / (scale : ℝ) := by
    calc _ ≤ f * ((1+64*S) / (scale : ℝ)) := mul_le_mul_of_nonneg_left rounded.2.2 f0
      _ ≤ _ := by rw [← mul_div_assoc]; apply div_le_div_of_nonneg_right _ width_pos.le; nlinarith only [f1, ideal]
  have factor := rounded_prefactor hp hpq hq
  have lower : (1 - 1 / 2 ^ 58) * f * z ≤ w * z := mul_le_mul_of_nonneg_right factor.1 z0
  have upper : w * z ≤ (1 + 1 / 2 ^ 58) * f * z := mul_le_mul_of_nonneg_right (show w ≤ (1 + 1 / 2 ^ 58) * f from factor.2) z0
  have floor := final_floor p q
  have normalization : f * S - f * z ≤ 65 / (scale : ℝ) := by rw [← mul_sub]; exact floorLoss
  change 0 ≤ Gamma s - f*S ∧ Gamma s - f*S ≤ _ at analytic
  change 0 ≤ w*z - decoded (unitKernel p q) ∧ w*z - decoded (unitKernel p q) ≤ _ at floor
  change |decoded (unitKernel p q) - Gamma s| ≤ _
  rw [abs_le]
  norm_num [scale] at lower upper normalization analytic floor ⊢
  constructor <;> nlinarith only [floor.1, floor.2, fz, analytic.1, analytic.2, normalization, lower, upper, mul_le_mul_of_nonneg_left zS f0]

end GammaUnit
