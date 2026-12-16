/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gamma64.Reduction
import Binary64.Round.Model
import Binary64.IntegerRatio
import Binary64.RoundingBound

namespace Gamma64

open Vjl GammaUnit

def fromDyadic (n d : Int) : Binary64 :=
  let k := n.fdiv d
  let p := n-k*d
  if k ≤ 0 ∧ p = 0 then .nan
  else if 172 ≤ k then .infinity false
  else if k < -512 then .zero (decide (k.fmod 2 = 1))
  else
    let (a,b) := reducedRatio k p d
    Binary64.Round.rounded a b

def gammaValue (x : Binary64) : Binary64 :=
  if x.isNaN then x
  else if !x.isFinite then if x.isequal (.infinity false) then .infinity false else .nan
  else if x.eqIEEE (.zero false) then .infinity (x.isequal (.zero true))
  else fromDyadic x.integerRatio.1 x.integerRatio.2

theorem remainder_eq (n d : Int) (hd : 0 < d) : n - n.fdiv d*d = n%d := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hd.le]
  have parts := Int.emod_add_ediv_mul n d
  lia

theorem remainder_bounds (n d : Int) (hd : 0 < d) : 0 ≤ n-n.fdiv d*d ∧ n-n.fdiv d*d < d := by
  rw [remainder_eq n d hd]
  exact ⟨Int.emod_nonneg _ hd.ne', Int.emod_lt_of_pos _ hd⟩

theorem split_value (n d : Int) (hd : 0 < d) : (n.fdiv d : ℝ) + fraction (n-n.fdiv d*d) d = fraction n d := by
  unfold GammaUnit.fraction
  push_cast
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  field_simp [d0.ne']
  ring

structure Accuracy (g : ℝ) (y : Binary64) : Prop where
  not_nan : y.isNaN = false
  sign : (y.less (.zero false) = true ∨ y.isequal (.zero true) = true) ↔ g < 0
  finite_error : y.isFinite = true → |(y.toRat : ℝ) - g| ≤ |g|/2^52 + 1/2^1075
  infinite_threshold : y.isFinite = false → (Binary64.Round.overflow : ℝ) ≤ |g| * (1 + 1/2^54)
  finite_threshold : y.isFinite = true → |g| * (1 - 1/2^54) < (Binary64.Round.overflow : ℝ)

theorem accurate_round {g a : ℝ} {y : Binary64} (nonzero : g ≠ 0)
    (approx : Numerical.RelativeError (1 / 2^54) g a) (rounded : Binary64.RoundingBound a y) :
    Accuracy g y := by
  obtain ⟨lower, upper⟩ := approx.magnitude
  refine ⟨rounded.notNaN, rounded.negative.trans (approx.negative_iff (by norm_num) nonzero), ?_, ?_, ?_⟩
  · intro finite
    have combined : (1 / 2^54 : ℝ) + (1 + 1/2^54)/2^53 ≤ 1/2^52 := by norm_num
    have widen := mul_le_mul_of_nonneg_left combined (abs_nonneg g)
    apply (rounded.error_after approx finite).trans
    exact add_le_add_left (by simpa only [mul_one_div] using widen) _
  · intro infinite
    have large : ¬|a| < (Binary64.Round.overflow : ℝ) := fun h => by
      have finite := rounded.finite.mpr h
      rw [infinite] at finite
      contradiction
    exact (le_of_not_gt large).trans upper
  · exact fun finite => lower.trans_lt (rounded.finite.mp finite)

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 4096 in
private theorem huge_accuracy {g : ℝ} (hl : 2^1024 < g) : Accuracy g (.infinity false) := by
  have g0 : 0 < g := lt_trans (by positivity) hl
  refine ⟨by decide, ?_, ?_, ?_, ?_⟩
  · simp [show (Binary64.infinity false).less (.zero false) = false by decide,
      show (Binary64.infinity false).isequal (.zero true) = false by decide, not_lt.mpr g0.le]
  · intro h; exact absurd h (by decide)
  · intro _
    rw [abs_of_pos g0]
    calc (Binary64.Round.overflow : ℝ) ≤ 2^1024 := by norm_num [Binary64.Round.overflow]
      _ ≤ g := hl.le
      _ ≤ _ := by linarith
  · intro h; exact absurd h (by decide)

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 4096 in
private theorem tiny_accuracy {g : ℝ} (small : |g| ≤ 1/2^1075) (sgn : Bool) (negative : sgn = true ↔ g < 0) :
    Accuracy g (.zero sgn) := by
  have zero : ((Binary64.zero sgn).toRat : ℝ) = 0 := by
    have rat : (Binary64.zero sgn).toRat = 0 := by cases sgn <;> decide +kernel
    rw [rat]; norm_num
  refine ⟨by cases sgn <;> decide, ?_, ?_, ?_, ?_⟩
  · rw [← negative]; cases sgn <;> decide
  · intro _; rw [zero, zero_sub, abs_neg]; linarith [abs_nonneg g]
  · intro h; exact absurd h (by cases sgn <;> decide)
  · intro _
    calc |g| * (1-1/2^54) ≤ |g| := by linarith [abs_nonneg g]
      _ ≤ 1/2^1075 := small
      _ < _ := by norm_num [Binary64.Round.overflow]

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 4096 in
theorem dyadic_accuracy {n d : Int} (hd : 0 < d) (hd' : d ≤ 2^1074)
    (regular : 0 < n.fdiv d ∨ 0 < n-n.fdiv d*d)
    (middle : let k := n.fdiv d; let p := n-k*d; let r := reducedRatio k p d;
      -512 ≤ k → k ≤ 171 → Accuracy (Real.Gamma (fraction n d)) (Binary64.Round.rounded r.1 r.2)) :
    Accuracy (Real.Gamma (fraction n d)) (fromDyadic n d) := by
  let k := n.fdiv d
  let p := n-k*d
  let t := fraction p d
  have split : (k : ℝ)+t = fraction n d := split_value n d hd
  have hp := remainder_bounds n d hd
  change 0 ≤ p ∧ p < d at hp
  change 0 < k ∨ 0 < p at regular
  have regular' : ¬(k ≤ 0 ∧ p = 0) := by lia
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have t0 : 0 ≤ t := div_nonneg (by exact_mod_cast hp.1) d0.le
  rw [fromDyadic, ite_eq_right regular']
  by_cases high : 172 ≤ k
  · rw [ite_eq_left high]
    apply huge_accuracy
    apply positive_cutoff
    rw [← split]
    have h : (172 : ℝ) ≤ k := by exact_mod_cast high
    linarith
  · rw [ite_eq_right high]
    by_cases low : k < -512
    · rw [ite_eq_left low]
      have p0 := regular.resolve_left (by lia : ¬0 < k)
      have tlo : 1/2^1074 ≤ t := calc
        (1:ℝ)/2^1074 ≤ 1/d := one_div_le_one_div_of_le d0 (by exact_mod_cast hd')
        _ ≤ _ := div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ p by lia)) d0.le
      have thi : 1/2^1074 ≤ 1-t := calc
        (1:ℝ)/2^1074 ≤ 1/d := one_div_le_one_div_of_le d0 (by exact_mod_cast hd')
        _ ≤ (d-p : ℝ)/d := div_le_div_of_nonneg_right (by exact_mod_cast (show 1 ≤ d-p by lia)) d0.le
        _ = _ := by dsimp [t, fraction]; field_simp
      have neg := negative_cutoff tlo thi (m := (-k).toNat) (by lia)
      have index : (((-k).toNat : ℕ) : ℝ) = -(k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by lia : 0 ≤ -k)
      rw [index, show t- -(k:ℝ) = k+t by ring, split] at neg
      apply tiny_accuracy neg.1
      rw [decide_eq_true_eq, neg.2, Nat.odd_iff, Int.fmod_eq_emod_of_nonneg _ (by decide : (0:Int) ≤ 2)]
      lia
    · rw [ite_eq_right low]
      exact middle (by lia) (by lia)

end Gamma64
