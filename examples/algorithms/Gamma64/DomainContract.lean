/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Gamma64
import Gamma64.DomainAccuracy
import Gamma64.DomainCases

namespace Gamma64

open Vjl GammaUnit

private instance (x : Binary64) : Decidable (pole x) := by unfold pole; infer_instance

private theorem pole_forms (x : Binary64) :
    Specs.gamma_negative_integer x ↔ x.isFinite = true ∧ pole x := by
  have divisor : (2 : Int)^(-x.decompose.2.1).toNat ≠ 0 := by positivity
  by_cases e : 0 ≤ x.decompose.2.1
  · simp [Specs.gamma_negative_integer, pole, e]
  · have expo : x.decompose.2.1 ≤ 0 := by lia
    simp [Specs.gamma_negative_integer, pole, e, divisor]

private theorem accurate_iff (y : Binary64) (g : ℝ) :
    Specs.gamma_accurate y g ↔ Accuracy g y := by
  have fields : Accuracy g y ↔ y.isNaN = false ∧
      ((y.less (.zero false) = true ∨ y.isequal (.zero true) = true) ↔ g < 0) ∧
      (y.isFinite = true → |(y.toRat : ℝ) - g| ≤ |g| / 2^52 + 1 / 2^1075) ∧
      (y.isFinite = false → (Binary64.Round.overflow : ℝ) ≤ |g| * (1 + 1 / 2^54)) ∧
      (y.isFinite = true → |g| * (1 - 1 / 2^54) < (Binary64.Round.overflow : ℝ)) :=
    ⟨fun a => ⟨a.not_nan, a.sign, a.finite_error, a.infinite_threshold, a.finite_threshold⟩,
     fun ⟨hn, hs, he, hi, hf⟩ => ⟨hn, hs, he, hi, hf⟩⟩
  rw [fields]
  simp only [Specs.gamma_accurate, decide_eq_decide, Int.cast_pow, Int.cast_ofNat,
    Int.cast_one, Int.cast_zero, Binary64.Round.overflow]
  cases y.isFinite <;> cases y.isNaN <;> simp

theorem contract_cases (x y : Binary64) : gamma64.ensures x y ↔
    if x.isZero = true then y.isequal (if x.isequal (.zero true) then .infinity true else .infinity false) = true
    else if x.isNaN = true ∨ x.isequal (.infinity true) = true ∨ x.isFinite = true ∧ pole x then y.isNaN = true
    else if x.isequal (.infinity false) then y.isequal (.infinity false) = true
    else x.isFinite = true ∧ (∀ n : Nat, (x.toRat : ℝ) ≠ -(n : ℝ)) ∧ Accuracy (Real.Gamma (x.toRat : ℝ)) y := by
  simp only [gamma64.ensures, Contract.present, eqIEEE_zero, pole_forms x, accurate_iff,
    ← not_or]
  by_cases z : x.isZero = true
  · simp [z]
  simp only [z]
  by_cases bad : x.isNaN = true ∨ x.isequal (.infinity true) = true ∨ x.isFinite = true ∧ pole x
  · simp [bad]
  simp only [bad, false_and, false_or, not_false_eq_true, true_and, ite_false]
  by_cases pos : x.isequal (.infinity false) = true <;> simp [pos]

private theorem finite_value (x : Binary64) (hf : x.isFinite = true) (hz : x.isZero = false) :
    gammaValue x = fromDyadic x.integerRatio.1 x.integerRatio.2 := by
  delta gammaValue
  simp [(Binary64.finite_fields hf).1, hf, eqIEEE_zero, hz]

theorem ordinary_guarantee {x : Binary64} (hf : x.isFinite = true) (hz : x.isZero = false) (noPole : ¬pole x) :
    (∀ n : Nat, (x.toRat : ℝ) ≠ -(n : ℝ)) ∧ Accuracy (Real.Gamma (x.toRat : ℝ)) (gammaValue x) := by
  let n := x.integerRatio.1
  let d := x.integerRatio.2
  have ratio := x.finite_ratio hf
  have hd := ratio.denominator_pos
  have cast : (x.toRat : ℝ) = GammaUnit.fraction n d := by rw [ratio.value]; simp [n,d,GammaUnit.fraction]
  have bounds := remainder_bounds n d hd
  have allowed : 0 < n.fdiv d ∨ 0 < n-n.fdiv d*d := by
    by_cases greater : 0 < n.fdiv d
    · exact Or.inl greater
    · right
      apply lt_of_le_of_ne bounds.1
      intro eq
      exact noPole ((pole_of_input x hf hz).mpr ⟨le_of_not_gt greater, eq.symm⟩)
  have domain := reduced_nonpole bounds.1 bounds.2 allowed
  rw [split_value n d hd] at domain
  rw [cast, finite_value x hf hz]
  exact ⟨domain, dyadic_guarantee hd ratio.denominator_bound allowed⟩

private theorem nonfinite_infinity {x : Binary64} (hf : x.isFinite = false) (hn : x.isNaN = false) :
    x = .infinity x.sign := by
  have exponent : x.exponent = 2047 := by simpa [Binary64.isFinite] using hf
  have fraction : x.fraction = 0 := by simpa [Binary64.isNaN, exponent] using hn
  have fields := Nat.mod_add_div x.magnitude Binary64.fractionSize
  change x.fraction + Binary64.fractionSize * x.exponent = x.magnitude at fields
  rw [fraction, exponent, Nat.zero_add, Nat.mul_comm] at fields
  exact (Binary64.pack_sign_magnitude x).symm.trans (congrArg (Binary64.pack x.sign) fields.symm)

private theorem finite_ne_infinity {x : Binary64} (hf : x.isFinite = true) (s : Bool) :
    ¬ x.isequal (.infinity s) = true := by
  intro h
  have hn : (Binary64.infinity s).isNaN = false := by cases s <;> decide
  have eq := Binary64.eq_of_isequal_of_notNaN h hn
  subst x
  cases s <;> contradiction

theorem gamma_meets_contract (x : Binary64) : gamma64.ensures x (gammaValue x) := by
  rw [contract_cases]
  by_cases hz : x.isZero = true
  · rw [ite_eq_left hz]
    have eq := Binary64.eq_zero_of_isZero hz
    cases s : x.sign <;> rw [s] at eq <;> subst x <;> decide +kernel
  · rw [ite_eq_right hz]
    cases hf : x.isFinite with
    | true =>
      have hn := (Binary64.finite_fields hf).1
      simp only [hn, Bool.false_eq_true, false_or, finite_ne_infinity hf, true_and, ite_false]
      have nz := Bool.eq_false_iff.mpr hz
      by_cases hp : pole x
      · rw [ite_eq_left hp, finite_value x hf nz, fromDyadic, ite_eq_left ((pole_of_input x hf nz).mp hp)]
        decide
      · rw [ite_eq_right hp]
        exact ordinary_guarantee hf nz hp
    | false =>
      by_cases nan : x.isNaN = true
      · simp [nan, gammaValue]
      · have eq := nonfinite_infinity hf (Bool.eq_false_iff.mpr nan)
        simp only [nan, Bool.false_eq_true, false_or, false_and, or_false]
        cases s : x.sign <;> rw [s] at eq <;> subst x
        · rw [ite_eq_right (by decide), ite_eq_left (by decide)]
          decide +kernel
        · rw [ite_eq_left (by decide)]
          decide +kernel

end Gamma64
