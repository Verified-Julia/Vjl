/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Program
import Mathlib.Algebra.CharP.Two

open Vjl Vjl.Logic Polynomial

namespace ReedSolomon

private theorem byte_derivative_coeff (xs : List Int) (j : Nat) :
    (bytePolynomial xs).derivative.coeff j =
      if (j + 1) % 2 = 0 then 0 else ofInt (xs.getD (j+1) 0) := by
  rw [coeff_derivative, bytePolynomial_coeff, ← Nat.cast_succ, CharTwo.natCast_eq_ite]
  simp [Nat.even_iff]

theorem rs_error_evaluator.entry.proof : rs_error_evaluator.entry.Obligations := by
  vjl_auto2

theorem rs_error_evaluator.loop1.proof : rs_error_evaluator.loop1.Obligations := by
  vjl_auto2
  case «rs_error_evaluator.loop1.inv.loop1.values» =>
    unfold Obl
    rw [iset_add_one, show (k + 1).toNat = k.toNat + 1 by lia]
    exact prefix_write evaluator 0 res ofInt _ k.toNat (by lia) (by assumption) values
  case «rs_error_evaluator.loop1.post(evaluator).2» =>
    apply Polynomial.ext
    intro j
    rw [bytePolynomial_coeff, lowCoefficients_coeff]
    split <;> rename_i h
    · exact values j (by lia)
    · rw [List.getD_eq_default _ _ (by lia), ofInt_zero]

theorem rs_locator_derivative.entry.proof : rs_locator_derivative.entry.Obligations := by
  vjl_auto2
  case «rs_locator_derivative.entry.inv.loop1.even_zero» =>
    simp [Obl, List.getD_eq_getElem?_getD]

theorem rs_locator_derivative.loop1.proof : rs_locator_derivative.loop1.Obligations := by
  vjl_auto2
  case «rs_locator_derivative.loop1.inv.loop1.values» =>
    unfold Obl
    have hk : 0 ≤ k := by lia
    rw [Int.tmod_eq_emod_of_nonneg hk] at *
    rw [show (k+1-1).toNat = (k-1).toNat + 1 by lia]
    apply prefix_write derivative 0 _ ofInt _ _ (by lia) _ values
    rw [byte_derivative_coeff, if_neg (by lia)]
    change ofInt (locator.getD (k+1-1).toNat 0) = _
    rw [show (k+1-1).toNat = (k-1).toNat + 1 by lia]
  case «rs_locator_derivative.loop1.inv.loop1.even_zero» =>
    intro j hj
    have hk : 0 ≤ k := by lia
    rw [Int.tmod_eq_emod_of_nonneg hk] at *
    have ne : (k-1).toNat ≠ j := by lia
    simpa only [List.getD_eq_getElem?_getD, List.getElem?_set_ne ne] using even_zero j hj
  case «rs_locator_derivative.loop1.inv.loop1.2.values» =>
    intro j hj
    have hk : 0 ≤ k := by lia
    rw [Int.tmod_eq_emod_of_nonneg hk] at *
    by_cases earlier : j < (k-1).toNat
    · exact values j earlier
    · have even : (j+1) % 2 = 0 := by lia
      rw [even_zero j even, ofInt_zero, byte_derivative_coeff, if_pos even]
  case «rs_locator_derivative.loop1.post(derivative).2» =>
    apply Polynomial.ext
    intro j
    rw [bytePolynomial_coeff]
    by_cases early : j < (k-1).toNat
    · exact values j early
    · rw [List.getD_eq_default _ _ (by lia), ofInt_zero, byte_derivative_coeff,
        List.getD_eq_default _ _ (by lia), ofInt_zero, ite_self]

theorem rs_forney_symbol.entry.proof : rs_forney_symbol.entry.Obligations := by
  vjl_auto2
  all_goals unfold Obl; subst_vars
  all_goals try simp only [toInt_eq_zero_iff, not_not] at *
  case «rs_forney_symbol.entry.post(y)» => simp_all [forneyAt, toInt_eq_zero_iff, toInt_ofInt]
  case «rs_forney_symbol.entry.post(y).2» => simp_all [forneyAt, toInt_ofInt]
  case «rs_forney_symbol.entry.post(y,res)» =>
    rw [fieldPow (toInt_fits _), fieldMul (toInt_fits _) (toInt_fits _), fieldXor]
    simp_all only [ofInt_toInt, forneyAt, if_pos, div_eq_mul_inv, gf_inv_eq_pow]
    rfl

theorem rs_forney_repair.entry.proof : rs_forney_repair.entry.Obligations := by
  vjl_auto2
  case «rs_forney_repair.entry.inv.loop1.generator_eq» =>
    unfold Obl
    subst_vars
    rw [fieldPow (by decide : IntTy.u8.InRange 2), ofInt_toInt, ofInt_two, gf_inv_eq_pow]
    rfl
  case «rs_forney_repair.entry.inv.loop1.point_eq» =>
    simp [Obl]

theorem rs_forney_repair.loop1.proof : rs_forney_repair.loop1.Obligations := by
  vjl_auto2
  case «rs_forney_repair.loop1.inv.loop1.point_eq» =>
    unfold Obl
    subst_vars
    rw [fieldMul (by assumption) (by assumption), ofInt_toInt, point_eq, generator_eq,
      show (i+1-1).toNat = (i-1).toNat + 1 by lia, pow_succ]
  case «rs_forney_repair.loop1.inv.loop1.values» =>
    unfold Obl
    rw [show (i+1-1).toNat = (i-1).toNat + 1 by lia]
    apply prefix_write corrected 0 _ id _ _ (by lia) _ values
    subst_vars
    rw [point_eq, evaluator_eq, derivative_eq]
    rfl
  case «rs_forney_repair.loop1.post(corrected).2» =>
    intro j hj
    exact values j (by lia)

end ReedSolomon
