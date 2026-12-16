/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gamma64.UnitRounding

namespace GammaUnit

open Real Finset

noncomputable def horner (t : ℝ) (n offset : ℕ) : ℝ :=
  match n with
  | 0 => 1
  | n + 1 => 1 + (t / (offset + 1 : ℕ)) * horner t n (offset + 1)

private theorem horner_sum (t : ℝ) (n j : ℕ) :
    horner t n j = ∑ k ∈ range (n + 1), t ^ k * j.factorial / (j + k).factorial := by
  induction n generalizing j with
  | zero => simp [horner, Nat.factorial_ne_zero]
  | succ n ih =>
    rw [horner, ih, sum_range_succ' (n := n + 1)]
    simp only [pow_zero, one_mul, Nat.add_zero, div_self (by positivity : (j.factorial : ℝ) ≠ 0)]
    rw [mul_sum, add_comm]
    apply congrArg (· + 1)
    apply sum_congr rfl
    intro k _
    rw [show j + 1 + k = j + (k + 1) by lia, Nat.factorial_succ j, pow_succ]
    push_cast
    field_simp

private theorem taylor_error {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    |horner t 31 0 - exp t| ≤ 1 / 2 ^ 90 := by
  have h := Real.exp_bound (x := t) (by rwa [abs_of_nonneg ht]) (n := 32) (by decide)
  rw [horner_sum, abs_sub_comm]
  simp only [Nat.factorial_zero, Nat.cast_one, mul_one, Nat.zero_add] at ⊢
  refine h.trans ?_
  rw [abs_of_nonneg ht]
  have small : t ^ 32 ≤ 1 := pow_le_one₀ ht ht'
  exact (mul_le_mul_of_nonneg_right small (by positivity)).trans (by norm_num [Nat.factorial])

private def logPartial : ℚ := ∑ m ∈ range 100, (1 / 2 : ℚ) ^ (m + 1) / (m + 1)

private theorem log_error : |decoded logTwo - log 2| ≤ 1 / 2 ^ 90 := by
  have h := Real.abs_log_sub_add_sum_range_le (x := 1 / 2) (by norm_num) 100
  rw [show (1 - 1 / 2 : ℝ) = 2⁻¹ by norm_num, Real.log_inv, ← sub_eq_add_neg] at h
  have repr : ((logPartial : ℚ) : ℝ) = ∑ m ∈ range 100, (1 / 2 : ℝ) ^ (m + 1) / (m + 1) := by
    simp [logPartial]
  rw [← repr] at h
  have near : |decoded logTwo - (logPartial : ℝ)| ≤ 1 / 2 ^ 94 := by
    unfold decoded
    have qbound : |(logTwo : ℚ) / (scale : ℚ) - logPartial| ≤ 1 / 2 ^ 94 := by decide +kernel
    have rbound := (Rat.cast_le (K := ℝ)).mpr qbound
    push_cast at rbound
    norm_num [logTwo, scale] at rbound ⊢
    exact rbound
  calc |decoded logTwo - log 2| ≤ |decoded logTwo - (logPartial : ℝ)| + |(logPartial : ℝ) - log 2| := abs_sub_le _ _ _
    _ ≤ _ := by norm_num at h near ⊢; linarith

private theorem exp_step (p : Int) {q : Int} (hq : 0 < q) (n j : ℕ) :
    let t := decoded logTwo * fraction p q
    let ideal := 1 + (t / (j + 1 : ℕ)) * decoded (fixedExp p q n (j + 1))
    let rounded := decoded (fixedExp p q (n + 1) j)
    0 ≤ ideal - rounded ∧ ideal - rounded ≤ 1 / (scale : ℝ) := by
  let a := logTwo * p * fixedExp p q n (j + 1)
  let b := scale * q * ((j + 1 : ℕ) : Int)
  have hb : 0 < b := by dsimp [b]; positivity
  have h := quotient_error a hb
  have normalized : (((a : ℝ) / b - (a.fdiv b : ℝ)) / scale) =
      (1 + (decoded logTwo * fraction p q / (j + 1 : ℕ)) * decoded (fixedExp p q n (j + 1))) - decoded (fixedExp p q (n+1) j) := by
    change _ = _ - decoded (scale + a.fdiv b)
    unfold decoded fraction
    dsimp [a, b]
    push_cast
    have hqR : (0 : ℝ) < q := by exact_mod_cast hq
    field_simp [width_pos.ne', hqR.ne']
    ring
  dsimp only
  rw [← normalized]
  exact ⟨div_nonneg h.1 width_pos.le, div_le_div_of_nonneg_right h.2 width_pos.le⟩

private theorem fraction_bounds {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    0 ≤ fraction p q ∧ fraction p q ≤ 1 := by
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  exact ⟨div_nonneg (by exact_mod_cast hp) hqR.le, (div_le_one hqR).mpr (by exact_mod_cast hpq)⟩

private theorem argument_bounds {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    0 ≤ decoded logTwo * fraction p q ∧ decoded logTwo * fraction p q ≤ 1 := by
  have hx := fraction_bounds hp hpq hq
  have hL : 0 ≤ decoded logTwo ∧ decoded logTwo ≤ 1 := by norm_num [decoded, scale, logTwo]
  exact ⟨mul_nonneg hL.1 hx.1, (mul_le_of_le_one_left hx.1 hL.2).trans hx.2⟩

private theorem exp_rounding {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) (n j : ℕ) :
    let t := decoded logTwo * fraction p q
    let v := decoded (fixedExp p q n j)
    0 ≤ horner t n j - v ∧ horner t n j - v ≤ n / (scale : ℝ) := by
  let t := decoded logTwo * fraction p q
  have ht := argument_bounds hp hpq hq
  induction n generalizing j with
  | zero => norm_num [horner, fixedExp, decoded, scale]
  | succ n ih =>
    have prev := ih (j + 1)
    let c := t / (j + 1 : ℕ)
    have c0 : 0 ≤ c := div_nonneg ht.1 (by positivity)
    have c1 : c ≤ 1 := by
      apply (div_le_one (by positivity : (0 : ℝ) < (j + 1 : ℕ))).mpr
      exact ht.2.trans (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) j])
    let err := horner t n (j + 1) - decoded (fixedExp p q n (j + 1))
    let loss := 1 + c * decoded (fixedExp p q n (j + 1)) - decoded (fixedExp p q (n + 1) j)
    have localError := exp_step p hq n j
    have split : horner t (n + 1) j - decoded (fixedExp p q (n + 1) j) = c * err + loss := by
      dsimp [horner, err, loss, c]; ring
    change 0 ≤ horner t (n + 1) j - _ ∧ _
    rw [split]
    constructor
    · exact add_nonneg (mul_nonneg c0 prev.1) localError.1
    · calc c * err + loss ≤ 1 * err + 1 / (scale : ℝ) := add_le_add (mul_le_mul_of_nonneg_right c1 prev.1) localError.2
        _ ≤ n / (scale : ℝ) + 1 / scale := by simpa only [one_mul] using add_le_add_left prev.2 (1 / (scale : ℝ))
        _ = _ := by push_cast; ring

theorem relative_exp_bounds {p q : Int} (hp : 0 ≤ p) (hpq : p ≤ q) (hq : 0 < q) :
    let v := decoded (fixedExp p q 31 0)
    let a := exp (log 2 * fraction p q)
    1 - 1 / 2 ^ 82 ≤ v / a ∧ v / a ≤ 1 + 1 / 2 ^ 82 := by
  let t := decoded logTwo * fraction p q
  let u := log 2 * fraction p q
  have ht := argument_bounds hp hpq hq
  have hx := fraction_bounds hp hpq hq
  have diff : |t - u| ≤ 1 / 2 ^ 90 := by
    dsimp [t,u]
    rw [← sub_mul, abs_mul, abs_of_nonneg hx.1]
    exact (mul_le_mul_of_nonneg_right log_error hx.1).trans (by nlinarith [hx.2])
  have hu : 0 ≤ u := mul_nonneg (log_nonneg (by norm_num)) hx.1
  have hu' : u ≤ 1 := (mul_le_of_le_one_left hx.1 (by linarith [Real.log_two_lt_d9])).trans hx.2
  have diffExp : |exp t - exp u| ≤ 6 / 2 ^ 90 := by
    have identity : exp t - exp u = exp u * (exp (t - u) - 1) := by rw [Real.exp_sub]; field_simp
    rw [identity, abs_mul, abs_of_pos (exp_pos _)]
    have bound := abs_exp_sub_one_le (x := t-u) (diff.trans (by norm_num))
    calc _ ≤ 3 * (2 * |t-u|) := mul_le_mul ((exp_le_exp.mpr hu').trans exp_one_lt_three.le) bound (abs_nonneg _) (by norm_num)
      _ ≤ _ := by linarith [diff]
  have tay := taylor_error ht.1 ht.2
  have rounding := exp_rounding hp hpq hq 31 0
  let v := decoded (fixedExp p q 31 0)
  have full : |v - exp u| ≤ 1 / 2 ^ 82 := by
    have rounded : |v - horner t 31 0| ≤ 31 / (scale : ℝ) := by rw [abs_sub_comm, abs_of_nonneg rounding.1]; exact rounding.2
    have h := (abs_sub_le v (horner t 31 0) (exp u)).trans (add_le_add_right ((abs_sub_le (horner t 31 0) (exp t) (exp u)).trans (add_le_add tay diffExp)) _)
    refine h.trans ?_
    norm_num [scale] at rounded ⊢
    linarith
  have e : 1 ≤ exp u := Real.one_le_exp hu
  have ratio : |v / exp u - 1| ≤ 1 / 2 ^ 82 := by
    have id : v / exp u - 1 = (v - exp u) / exp u := by field_simp
    rw [id, abs_div, abs_of_pos (exp_pos _)]
    refine (div_le_iff₀ (exp_pos u)).mpr (full.trans ?_)
    nlinarith
  exact ⟨by linarith [(abs_le.mp ratio).1], by linarith [(abs_le.mp ratio).2]⟩

end GammaUnit
