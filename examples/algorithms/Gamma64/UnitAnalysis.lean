/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith

namespace GammaUnit

open MeasureTheory Set Real

noncomputable def lowerIntegral (s : ℝ) : ℝ := ∫ t in (0 : ℝ)..64, exp (-t) * t ^ (s - 1)

noncomputable def series (s : ℝ) : ℕ → ℝ
  | 0 => 0
  | n + 1 => (1 + 64 * series (s + 1) n) / s

noncomputable def rising (s : ℝ) : ℕ → ℝ
  | 0 => 1
  | n + 1 => s * rising (s + 1) n

noncomputable def prefactor (s : ℝ) : ℝ := exp (-64) * (64 : ℝ) ^ s

private theorem complex_lower (s : ℝ) : Complex.partialGamma (s : ℂ) 64 = (lowerIntegral s : ℂ) := by
  rw [Complex.partialGamma, lowerIntegral, ← intervalIntegral.integral_ofReal]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 64)] at ht
  dsimp only
  rw [Complex.ofReal_mul, Complex.ofReal_cpow ht.1]
  push_cast
  rfl

private theorem lower_step {s : ℝ} (hs : 0 < s) :
    s * lowerIntegral s = lowerIntegral (s + 1) + prefactor s := by
  have h := Complex.partialGamma_add_one (s := (s : ℂ)) (X := 64) (by simpa using hs) (by norm_num)
  rw [← Complex.ofReal_one, ← Complex.ofReal_add, complex_lower, complex_lower,
    ← Complex.ofReal_cpow (by norm_num : (0 : ℝ) ≤ 64)] at h
  norm_cast at h
  norm_num [prefactor] at h ⊢
  linarith

private theorem rising_pos {s : ℝ} (hs : 0 < s) (n : ℕ) : 0 < rising s n := by
  induction n generalizing s with
  | zero => norm_num [rising]
  | succ n ih => exact mul_pos hs (ih (by linarith))

private theorem expansion {s : ℝ} (hs : 0 < s) (n : ℕ) :
    lowerIntegral s = prefactor s * series s n + lowerIntegral (s + n) / rising s n := by
  induction n generalizing s with
  | zero => simp [series, rising]
  | succ n ih =>
    have step := lower_step hs
    rw [ih (show 0 < s + 1 by linarith)] at step
    have factor : prefactor (s + 1) = prefactor s * 64 := by
      simp only [prefactor, Real.rpow_add (by norm_num : (0 : ℝ) < 64), Real.rpow_one]
      ring
    have shift : s + (n + 1 : ℕ) = s + 1 + n := by push_cast; ring
    rw [factor] at step
    rw [series, rising, shift]
    field_simp [hs.ne', (rising_pos (s := s + 1) (by linarith) n).ne'] at step ⊢
    linarith

private theorem lower_nonneg (s : ℝ) : 0 ≤ lowerIntegral s := by
  apply intervalIntegral.integral_nonneg (by norm_num)
  exact fun t ht => mul_nonneg (exp_pos _).le (rpow_nonneg ht.1 _)

private theorem lower_upper {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) (n : ℕ) :
    lowerIntegral (s + n) ≤ (64 : ℝ) ^ (n + 2) := by
  have integrable : IntervalIntegrable (fun t : ℝ => exp (-t) * t ^ (s + n - 1)) volume 0 64 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 64)]
    exact (GammaIntegral_convergent (s := s + n) (by positivity)).mono_set Ioc_subset_Ioi_self
  have bound : ∀ t ∈ Icc (0 : ℝ) 64, exp (-t) * t ^ (s + n - 1) ≤ (64 : ℝ) ^ (n + 1) := by
    intro t ht
    have e : exp (-t) ≤ 1 := by rw [Real.exp_le_one_iff]; linarith [ht.1]
    have pow₁ := Real.rpow_le_rpow ht.1 ht.2 (by linarith [Nat.cast_nonneg (α := ℝ) n] : 0 ≤ s + n - 1)
    have pow₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 64)
      (by push_cast; linarith : s + n - 1 ≤ ((n + 1 : ℕ) : ℝ))
    rw [Real.rpow_natCast] at pow₂
    calc exp (-t) * t ^ (s + n - 1) ≤ 1 * t ^ (s + n - 1) := mul_le_mul_of_nonneg_right e (Real.rpow_nonneg ht.1 _)
      _ ≤ _ := by simpa only [one_mul] using pow₁.trans pow₂
  calc lowerIntegral (s + n) ≤ ∫ _ in (0 : ℝ)..64, (64 : ℝ) ^ (n + 1) :=
        intervalIntegral.integral_mono_on (by norm_num) integrable intervalIntegrable_const bound
    _ = _ := by simp [intervalIntegral.integral_const, pow_succ, mul_comm, smul_eq_mul]

private theorem factorial_le_rising {s : ℝ} (hs : 1 ≤ s) (n : ℕ) : (n.factorial : ℝ) ≤ rising s n := by
  have stronger : ∀ (k : ℕ) {z : ℝ}, 1 ≤ z → (k.factorial : ℝ) ≤ rising z k := by
    intro k
    induction k with
    | zero => simp [rising]
    | succ k ih =>
      intro z hz
      have recur : rising z (k + 1) = (z + k) * rising z k := by
        clear ih
        induction k generalizing z with
        | zero => simp [rising]
        | succ k hk =>
          rw [rising, hk (z := z + 1) (by linarith)]
          simp only [rising, Nat.cast_add, Nat.cast_one]
          ring
      rw [recur, Nat.factorial_succ, Nat.cast_mul]
      apply mul_le_mul _ (ih hz) (by positivity) (by positivity)
      push_cast
      linarith
  exact stronger n hs

private theorem tail_error {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) :
    0 ≤ Gamma s - lowerIntegral s ∧ Gamma s - lowerIntegral s ≤ 1 / 2 ^ 63 := by
  let f := fun t : ℝ => exp (-t) * t ^ (s - 1)
  have integrable := GammaIntegral_convergent (s := s) (by linarith)
  have part : IntegrableOn f (Ioc 0 64) := integrable.mono_set Ioc_subset_Ioi_self
  have tail : IntegrableOn f (Ioi 64) := integrable.mono_set (Ioi_subset_Ioi (by norm_num))
  have split : Gamma s - lowerIntegral s = ∫ t in Ioi 64, f t := by
    rw [Gamma_eq_integral (by linarith), lowerIntegral, intervalIntegral.integral_of_le (by norm_num)]
    change (∫ t in Ioi 0, f t) - _ = _
    rw [← Ioc_union_Ioi_eq_Ioi (by norm_num : (0 : ℝ) ≤ 64), setIntegral_union Ioc_disjoint_Ioi_same measurableSet_Ioi part tail]
    ring
  rw [split]
  constructor
  · apply setIntegral_nonneg measurableSet_Ioi
    intro t ht
    exact mul_nonneg (exp_pos _).le (rpow_nonneg (by linarith [mem_Ioi.mp ht]) _)
  · have comparable : ∀ t ∈ Ioi (64 : ℝ), f t ≤ 4 * exp (-(3/4) * t) := by
      intro t ht
      have h64 := mem_Ioi.mp ht
      have power : t ^ (s - 1) ≤ t := by
        simpa using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ t) (by linarith : s - 1 ≤ 1)
      have linear : t ≤ 4 * exp (t / 4) := by linarith [Real.add_one_le_exp (t / 4)]
      calc f t ≤ exp (-t) * (4 * exp (t / 4)) := mul_le_mul_of_nonneg_left (power.trans linear) (exp_pos _).le
        _ = _ := by rw [mul_left_comm, ← exp_add]; congr 2; ring
    have estimate := setIntegral_mono_on tail ((integrableOn_exp_mul_Ioi (by norm_num : -(3/4 : ℝ) < 0) 64).const_mul 4) measurableSet_Ioi comparable
    rw [integral_const_mul, integral_exp_mul_Ioi (by norm_num)] at estimate
    have large : (2 : ℝ) ^ 66 ≤ exp 48 := by
      calc (2 : ℝ) ^ 66 ≤ (8/3 : ℝ)^48 := by norm_num
        _ ≤ (exp 1)^48 := by gcongr; linarith [Real.exp_one_gt_d9]
        _ = exp 48 := by rw [← Real.exp_nat_mul]; norm_num
    refine estimate.trans ?_
    norm_num at ⊢
    rw [Real.exp_neg]
    field_simp [Real.exp_pos (48 : ℝ)]
    norm_num at large ⊢
    linarith

set_option maxRecDepth 4096 in
set_option exponentiation.threshold 300 in
theorem analytic_error {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) :
    0 ≤ Gamma s - prefactor s * series s 256 ∧ Gamma s - prefactor s * series s 256 ≤ 1 / 2 ^ 62 := by
  have tail := tail_error hs hs'
  have exactExpansion := expansion (s := s) (by linarith) 256
  have risingPositive := rising_pos (s := s) (by linarith) 256
  have low := div_nonneg (lower_nonneg (s + 256)) risingPositive.le
  have high : lowerIntegral (s + 256) / rising s 256 ≤ 1 / 2 ^ 63 := by
    apply (div_le_iff₀ risingPositive).mpr
    calc lowerIntegral (s + 256) ≤ (64 : ℝ) ^ (256 + 2 : ℕ) := lower_upper hs hs' 256
      _ ≤ (1 / 2 ^ 63 : ℝ) * (Nat.factorial 256 : ℝ) := by
        rw [div_mul_eq_mul_div, one_mul]
        apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2 ^ 63)).mpr
        exact_mod_cast (by decide +kernel : (64 : ℕ) ^ (256 + 2) * 2 ^ 63 ≤ Nat.factorial 256)
      _ ≤ _ := mul_le_mul_of_nonneg_left (factorial_le_rising hs 256) (by norm_num)
  norm_num only [Nat.cast_ofNat] at exactExpansion low high
  constructor <;> linarith [tail.1, tail.2]

theorem gamma_le_one {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) : Gamma s ≤ 1 := by
  have h := Real.convexOn_Gamma.2 (by norm_num : (1 : ℝ) ∈ Ioi 0) (by norm_num : (2 : ℝ) ∈ Ioi 0)
    (by linarith : 0 ≤ 2 - s) (by linarith : 0 ≤ s - 1) (by ring : 2 - s + (s - 1) = 1)
  simp only [smul_eq_mul, Real.Gamma_one, Real.Gamma_two, mul_one] at h
  convert h using 1 <;> congr 1 <;> ring

theorem half_le_gamma {s : ℝ} (hs : 1 ≤ s) (hs' : s ≤ 2) : 1 / 2 ≤ Gamma s := by
  have atNext := Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num : (2 : ℝ) ∈ Ici 2)
    (by change 2 ≤ s + 1; linarith : s + 1 ∈ Ici (2 : ℝ)) (by linarith)
  rw [Real.Gamma_two, Real.Gamma_add_one (by linarith : s ≠ 0)] at atNext
  have h := mul_nonneg (sub_nonneg.mpr hs') (Real.Gamma_pos_of_pos (by linarith : 0 < s)).le
  nlinarith

end GammaUnit
