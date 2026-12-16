/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gamma64.UnitAnalysis
import Gamma64.UnitModel
import Mathlib.Tactic.NormNum

namespace GammaUnit

open Real Finset

noncomputable def decoded (n : Int) : ℝ := n / (scale : ℝ)

noncomputable def fraction (p q : Int) : ℝ := p / (q : ℝ)

theorem width_pos : (0 : ℝ) < (scale : ℝ) := by norm_num [scale]

theorem quotient_error (a : Int) {b : Int} (hb : 0 < b) :
    0 ≤ (a : ℝ) / b - (a.fdiv b : ℝ) ∧ (a : ℝ) / b - (a.fdiv b : ℝ) ≤ 1 := by
  rw [Int.fdiv_eq_ediv_of_nonneg a hb.le]
  have realPos : (0 : ℝ) < b := by exact_mod_cast hb
  constructor
  · apply sub_nonneg.mpr
    apply (le_div_iff₀ realPos).mpr
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  · apply sub_le_iff_le_add.mpr
    apply (div_le_iff₀ realPos).mpr
    rw [add_comm]
    exact_mod_cast (Int.lt_ediv_add_one_mul_self a hb).le

theorem quotient_nonneg {a b : Int} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a.fdiv b := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hb.le]
  exact Int.ediv_nonneg ha hb.le

private theorem sum_nonneg (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) (n j : ℕ) : 0 ≤ fixedSeries p q n j := by
  induction n generalizing j with
  | zero => rfl
  | succ n ih =>
    apply quotient_nonneg
    · have h := ih (j + 1)
      positivity
    · positivity

private theorem sum_step_error (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) (n j : ℕ) :
    let next := decoded (fixedSeries p q n (j + 1))
    let here := decoded (fixedSeries p q (n + 1) j)
    let s := 1 + fraction p q + j
    0 ≤ (1 + 64 * next) / s - here ∧ (1 + 64 * next) / s - here ≤ 1 / (scale : ℝ) := by
  let a := q * (scale + 64 * fixedSeries p q n (j + 1))
  let b := ((j + 1 : ℕ) : Int) * q + p
  have hb : 0 < b := by dsimp [b]; positivity
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb
  have hqR : (0 : ℝ) < q := by exact_mod_cast hq
  have h := quotient_error a hb
  have normalized : (((a : ℝ) / b - (a.fdiv b : ℝ)) / scale) =
      (1 + 64 * decoded (fixedSeries p q n (j + 1))) / (1 + fraction p q + j) -
      decoded (fixedSeries p q (n + 1) j) := by
    change _ = _ - decoded (a.fdiv b)
    unfold decoded fraction
    have hb' : (b : ℝ) = (1 + (p : ℝ) / q + j) * q := by
      dsimp [b]
      push_cast
      field_simp [hqR.ne']
      ring
    have hs : (0 : ℝ) < 1 + (p : ℝ) / q + j := by positivity
    rw [hb']
    dsimp [a]
    push_cast
    field_simp [width_pos.ne', hqR.ne', hs.ne']
  dsimp only
  rw [← normalized]
  exact ⟨div_nonneg h.1 width_pos.le, div_le_div_of_nonneg_right h.2 width_pos.le⟩

theorem series_rounding (p q : Int) (hp : 0 ≤ p) (hq : 0 < q) (n j : ℕ) :
    let s := 1 + fraction p q + j
    let z := decoded (fixedSeries p q n j)
    0 ≤ z ∧ z ≤ series s n ∧ series s n - z ≤ (1 + 64 * series s n) / (scale : ℝ) := by
  have hz : 0 ≤ decoded (fixedSeries p q n j) := div_nonneg (by exact_mod_cast sum_nonneg p q hp hq n j) width_pos.le
  refine ⟨hz, ?_⟩
  clear hz
  induction n generalizing j with
  | zero => norm_num [series, fixedSeries, decoded, scale]
  | succ n ih =>
    let s := 1 + fraction p q + j
    let z := decoded (fixedSeries p q n (j + 1))
    let here := decoded (fixedSeries p q (n + 1) j)
    have hs : 0 < s := by dsimp [s, fraction]; positivity
    have hn := ih (j + 1)
    have shift : 1 + fraction p q + ((j + 1 : ℕ) : ℝ) = s + 1 := by dsimp [s]; push_cast; ring
    rw [shift] at hn
    have localError := sum_step_error p q hp hq n j
    change 0 ≤ (1 + 64 * z) / s - here ∧ _ at localError
    change here ≤ series s (n + 1) ∧ _
    have split : series s (n + 1) - here = (64 / s) * (series (s + 1) n - z) + ((1 + 64 * z) / s - here) := by
      rw [series]
      ring
    constructor
    · apply sub_nonneg.mp
      rw [split]
      exact add_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hn.1)) localError.1
    · rw [split]
      calc _ ≤ (64 / s) * ((1 + 64 * series (s + 1) n) / (scale : ℝ)) + 1 / (scale : ℝ) :=
            add_le_add (mul_le_mul_of_nonneg_left hn.2 (by positivity)) localError.2
        _ = _ := by rw [series]; ring

end GammaUnit
