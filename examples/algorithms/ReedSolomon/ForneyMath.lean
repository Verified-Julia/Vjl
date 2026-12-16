/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.Tactic

namespace ReedSolomon

open Polynomial
open scoped BigOperators Polynomial

variable {F I : Type*} [Field F] [DecidableEq I]

noncomputable def errorLocator (support : Finset I) (point : I → F) : F[X] :=
  ∏ i ∈ support, (1 - C (point i) * X)

noncomputable def errorEvaluator (support : Finset I) (point amplitude : I → F) : F[X] :=
  ∑ i ∈ support, C (amplitude i * point i) * errorLocator (support.erase i) point

omit [DecidableEq I] in
theorem errorLocator_coeff_zero (support : Finset I) (point : I → F) :
    (errorLocator support point).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero, errorLocator, eval_prod]
  simp

theorem errorLocator_erase (support : Finset I) (point : I → F) {i : I} (hi : i ∈ support) :
    errorLocator support point = (1 - C (point i) * X) * errorLocator (support.erase i) point :=
  (Finset.mul_prod_erase _ _ hi).symm

private theorem factor_eval_zero {x y : F} (hy : y ≠ 0) :
    1 - x * y⁻¹ = 0 ↔ x = y := by
  rw [sub_eq_zero, eq_comm, ← div_eq_mul_inv, div_eq_one_iff_eq hy]

omit [DecidableEq I] in
theorem errorLocator_root_iff (support : Finset I) (point : I → F) {x : F} (hx : x ≠ 0) :
    (errorLocator support point).eval x⁻¹ = 0 ↔ ∃ i ∈ support, point i = x := by
  rw [errorLocator, eval_prod, Finset.prod_eq_zero_iff]
  simp only [eval_sub, eval_one, eval_mul, eval_C, eval_X, factor_eval_zero hx]

theorem erased_locator_at_point_ne_zero (support : Finset I) (point : I → F)
    (distinct : Set.InjOn point (support : Set I)) {i : I} (hi : i ∈ support)
    (hx : point i ≠ 0) :
    (errorLocator (support.erase i) point).eval (point i)⁻¹ ≠ 0 := by
  intro h
  obtain ⟨j, hj, heq⟩ := (errorLocator_root_iff _ _ hx).mp h
  exact (Finset.mem_erase.mp hj).1 (distinct (Finset.mem_erase.mp hj).2 hi heq)

theorem errorEvaluator_at_point (support : Finset I) (point amplitude : I → F)
    {i : I} (hi : i ∈ support) (hx : point i ≠ 0) :
    (errorEvaluator support point amplitude).eval (point i)⁻¹ =
      amplitude i * point i * (errorLocator (support.erase i) point).eval (point i)⁻¹ := by
  rw [errorEvaluator, eval_finsetSum]
  simp only [eval_mul, eval_C]
  apply Finset.sum_eq_single i
  · intro j hj hji
    have root := (errorLocator_root_iff (support.erase j) point hx).mpr
      ⟨i, Finset.mem_erase.mpr ⟨Ne.symm hji, hi⟩, rfl⟩
    rw [root, mul_zero]
  · exact fun h => (h hi).elim

theorem errorLocator_derivative_at_point (support : Finset I) (point : I → F)
    {i : I} (hi : i ∈ support) (hx : point i ≠ 0) :
    (errorLocator support point).derivative.eval (point i)⁻¹ =
      -(point i) * (errorLocator (support.erase i) point).eval (point i)⁻¹ := by
  rw [errorLocator_erase support point hi, derivative_mul]
  simp [hx]

theorem forney_residue (support : Finset I) (point amplitude : I → F)
    (distinct : Set.InjOn point (support : Set I)) {i : I} (hi : i ∈ support)
    (hx : point i ≠ 0) :
    -((errorEvaluator support point amplitude).eval (point i)⁻¹) /
        (errorLocator support point).derivative.eval (point i)⁻¹ = amplitude i := by
  rw [errorEvaluator_at_point support point amplitude hi hx,
    errorLocator_derivative_at_point support point hi hx]
  have h := erased_locator_at_point_ne_zero support point distinct hi hx
  apply (div_eq_iff (mul_ne_zero (neg_ne_zero.mpr hx) h)).mpr
  ring

theorem errorLocator_coprime_evaluator (support : Finset I) (point amplitude : I → F)
    (distinct : Set.InjOn point (support : Set I))
    (point_ne : ∀ i ∈ support, point i ≠ 0) (amplitude_ne : ∀ i ∈ support, amplitude i ≠ 0) :
    IsCoprime (errorLocator support point) (errorEvaluator support point amplitude) := by
  apply IsCoprime.prod_left
  intro i hi
  have hx := point_ne i hi
  have nonzero : (errorEvaluator support point amplitude).eval (point i)⁻¹ ≠ 0 := by
    rw [errorEvaluator_at_point support point amplitude hi hx]
    exact mul_ne_zero (mul_ne_zero (amplitude_ne i hi) hx)
      (erased_locator_at_point_ne_zero support point distinct hi hx)
  have factor : (1 - C (point i) * X : F[X]) = C (-(point i)) * (X - C (point i)⁻¹) := by
    rw [mul_sub, ← C_mul, neg_mul, mul_inv_cancel₀ hx, map_neg, map_neg, map_one]
    ring
  rw [factor, isCoprime_mul_unit_left_left (isUnit_C.mpr (neg_ne_zero.mpr hx).isUnit)]
  apply (irreducible_X_sub_C _).coprime_iff_not_dvd.mpr
  simpa only [dvd_iff_isRoot, IsRoot.def] using nonzero

omit [DecidableEq I] in
theorem errorLocator_natDegree (support : Finset I) (point : I → F)
    (point_ne : ∀ i ∈ support, point i ≠ 0) :
    (errorLocator support point).natDegree = support.card := by
  have linear (i) (hi : i ∈ support) : (1 - C (point i) * X : F[X]).natDegree = 1 := by
    rw [natDegree_sub_eq_right_of_natDegree_lt] <;> simp [point_ne i hi]
  rw [errorLocator, natDegree_prod _ _ (fun i hi hz => by simpa [hz] using linear i hi)]
  simpa using Finset.sum_congr rfl linear

theorem errorEvaluator_degree_lt (support : Finset I) (point amplitude : I → F)
    (point_ne : ∀ i ∈ support, point i ≠ 0) :
    (errorEvaluator support point amplitude).degree < support.card := by
  rw [degree_lt_iff_coeff_zero]
  intro k hk
  rw [errorEvaluator, finsetSum_coeff]
  apply Finset.sum_eq_zero
  intro i hi
  rw [coeff_C_mul, coeff_eq_zero_of_natDegree_lt, mul_zero]
  rw [errorLocator_natDegree _ _ (fun j hj => point_ne j (Finset.mem_of_mem_erase hj)),
    Finset.card_erase_of_mem hi]
  have := Finset.card_pos.mpr ⟨i, hi⟩
  lia


noncomputable def errorSyndrome (support : Finset I) (point amplitude : I → F) (n : Nat) : F[X] :=
  ∑ i ∈ support, C (amplitude i * point i) *
    ∑ k ∈ Finset.range n, (C (point i) * X) ^ k

omit [DecidableEq I] in
theorem errorSyndrome_coeff (support : Finset I) (point amplitude : I → F) (n k : Nat) :
    (errorSyndrome support point amplitude n).coeff k =
      if k < n then ∑ i ∈ support, amplitude i * point i ^ (k + 1) else 0 := by
  simp only [errorSyndrome, finsetSum_coeff, coeff_C_mul, mul_pow, ← C_pow]
  split <;> simp_all [pow_succ', mul_assoc]

theorem errorSyndrome_key_equation (support : Finset I) (point amplitude : I → F) (n : Nat) :
    X ^ n ∣ errorLocator support point * errorSyndrome support point amplitude n -
      errorEvaluator support point amplitude := by
  rw [errorSyndrome, errorEvaluator, Finset.mul_sum, ← Finset.sum_sub_distrib]
  apply Finset.dvd_sum
  intro i hi
  let row := errorLocator (support.erase i) point
  let weight := C (amplitude i * point i)
  let u := C (point i) * (X : F[X])
  change X ^ n ∣ errorLocator support point * (weight * ∑ k ∈ Finset.range n, u ^ k) - weight * row
  have factor : errorLocator support point = (1 - u) * row := errorLocator_erase _ _ hi
  rw [factor]
  refine ⟨-(weight * row * C (point i) ^ n), ?_⟩
  calc
    (1-u) * row * (weight * ∑ k ∈ Finset.range n, u^k) - weight * row =
      weight * row * ((1-u) * ∑ k ∈ Finset.range n, u^k) - weight * row := by ring
    _ = _ := by rw [mul_neg_geom_sum, show u^n = C (point i)^n * X^n from mul_pow _ _ _]; ring


noncomputable def lowCoefficients (p : F[X]) (n : Nat) : F[X] :=
  open Classical in Polynomial.ofFn n (fun i => p.coeff i)

theorem lowCoefficients_coeff (p : F[X]) (n i : Nat) :
    (lowCoefficients p n).coeff i = if i < n then p.coeff i else 0 := by
  by_cases h : i < n <;> simp [lowCoefficients, h, Nat.le_of_not_gt]

theorem lowCoefficients_eq {p q : F[X]} {n : Nat} (key : X ^ n ∣ p - q)
    (bound : q.degree < (n : WithBot Nat)) : lowCoefficients p n = q := by
  ext i
  rw [lowCoefficients_coeff]
  split <;> rename_i h
  · have eq := X_pow_dvd_iff.mp key i h
    simpa [sub_eq_zero] using eq
  · exact ((degree_lt_iff_coeff_zero q n).mp bound i (Nat.le_of_not_gt h)).symm

noncomputable def forneyAt (y z : F) (locator evaluator derivative : F[X]) : F :=
  open Classical in if locator.eval z = 0 then y + evaluator.eval z / derivative.eval z else y

theorem forneyAt_correct (support : Finset I) (point amplitude : I → F) {n : Nat}
    (enough : support.card ≤ n) (distinct : Function.Injective point)
    (point_ne : ∀ i, point i ≠ 0) (i : I) (y : F) :
    forneyAt y (point i)⁻¹ (errorLocator support point)
      (lowCoefficients (errorSyndrome support point amplitude n * errorLocator support point) n)
      (errorLocator support point).derivative = if i ∈ support then y - amplitude i else y := by
  have key := errorSyndrome_key_equation support point amplitude n
  rw [mul_comm (errorLocator support point)] at key
  have bound := (errorEvaluator_degree_lt support point amplitude (fun j _ => point_ne j)).trans_le
    (WithBot.coe_le_coe.mpr enough)
  rw [lowCoefficients_eq key bound, forneyAt]
  by_cases hi : i ∈ support
  · rw [if_pos hi, if_pos ((errorLocator_root_iff _ _ (point_ne i)).mpr ⟨i, hi, rfl⟩)]
    have residue := forney_residue support point amplitude distinct.injOn hi (point_ne i)
    rw [neg_div] at residue
    rw [sub_eq_add_neg, ← residue, neg_neg]
  · rw [if_neg hi, if_neg]
    intro h
    obtain ⟨j, hj, eq⟩ := (errorLocator_root_iff _ _ (point_ne i)).mp h
    exact hi (distinct eq ▸ hj)

end ReedSolomon
