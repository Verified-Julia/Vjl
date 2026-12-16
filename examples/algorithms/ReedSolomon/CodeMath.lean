/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.CodeSpecs
import ReedSolomon.ForneyMath
import ReedSolomon.KeyEquation
import Mathlib.Data.List.TakeDrop

open Polynomial Vjl

noncomputable section

namespace ReedSolomon

theorem bytePolynomial_cons (a : Int) (xs : List Int) :
    bytePolynomial (a :: xs) = C (ofInt a) + bytePolynomial xs * X := by
  apply Polynomial.ext
  intro i
  cases i with
  | zero => simp [bytePolynomial_coeff, List.getD_eq_getElem?_getD]
  | succ i => simp [bytePolynomial_coeff, coeff_mul_X, List.getD_eq_getElem?_getD]

theorem eval_drop_step (xs : List Int) {i : Int} (lo : 1 ≤ i) (hi : i ≤ xs.length)
    (z : GF256) :
    (bytePolynomial (xs.drop (i-1).toNat)).eval z =
      ofInt xs⟦i⟧ + z * (bytePolynomial (xs.drop i.toNat)).eval z := by
  have lt : (i-1).toNat < xs.length := by lia
  have next : (i-1).toNat + 1 = i.toNat := by lia
  rw [List.drop_eq_getElem_cons lt, next, bytePolynomial_cons]
  simp only [eval_add, eval_C, eval_mul, eval_X, idx, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem lt, Option.getD_some, mul_comm]

theorem evalFrom_defined (xs : List Int) (point i : Int) (lo : 1 ≤ i) :
    Specs.rs_eval_from.ok xs point i = true := by
  rw [Specs.rs_eval_from.ok, decide_eq_true_eq]
  intro hi
  exact ⟨⟨lo, by lia⟩, evalFrom_defined xs point (i+1) (by lia)⟩
termination_by (xs.length - i + 1 : Int).toNat
decreasing_by lia

theorem evalFrom_eq (xs : List Int) {point : Int} (hp : IntTy.u8.InRange point)
    (i : Int) (lo : 1 ≤ i) :
    Specs.rs_eval_from xs point i =
      toInt ((bytePolynomial (xs.drop (i-1).toNat)).eval (ofInt point)) := by
  rw [Specs.rs_eval_from]
  split <;> rename_i h
  · rw [List.drop_eq_nil_of_le (by lia), bytePolynomial_nil, eval_zero]
    rfl
  · have next := evalFrom_eq xs hp (i+1) (by lia)
    rw [Int.add_sub_cancel] at next
    rw [next, fieldMul hp (toInt_fits _), fieldXor, ofInt_toInt, ofInt_toInt,
      eval_drop_step xs lo (by lia)]
termination_by (xs.length - i + 1 : Int).toNat
decreasing_by lia

theorem word_eval (xs : List Int) {point : Int} (hp : IntTy.u8.InRange point) :
    Specs.rs_eval_from xs point 1 =
      toInt ((bytePolynomial xs).eval (ofInt point)) := by
  simpa using evalFrom_eq xs hp 1 (by decide)

theorem codeword_root {x : List Int} {k : Int} (code : Specs.rs_codeword x k)
    {j : ℕ} (hj : 1 ≤ j) (range_j : (j : Int) ≤ x.length - k) :
    (bytePolynomial x).eval (alpha ^ j) = 0 := by
  have value := (code j (mem_irange.mpr ⟨by exact_mod_cast hj, range_j⟩)).2
  rw [fieldPow (a := 2) (by decide), word_eval x (toInt_fits _), ofInt_toInt] at value
  simpa using congrArg ofInt value

theorem errorSolution {I : Type*} [DecidableEq I] (support : Finset I)
    (point amplitude : I → GF256) (n : ℕ) (distinct : Set.InjOn point (support : Set I))
    (nonzero : ∀ i ∈ support, point i ≠ 0) (active : ∀ i ∈ support, amplitude i ≠ 0) :
    LocatorSolution (errorSyndrome support point amplitude n) n support.card
      ⟨errorLocator support point, errorEvaluator support point amplitude⟩ :=
  ⟨errorSyndrome_key_equation .., errorLocator_natDegree _ _ nonzero,
    errorEvaluator_degree_lt _ _ _ nonzero, errorLocator_coeff_zero ..,
    errorLocator_coprime_evaluator _ _ _ distinct nonzero active⟩

end ReedSolomon
