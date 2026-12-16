/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.FieldModel
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.Data.List.GetD

open Polynomial

noncomputable section

namespace ReedSolomon

def bytePolynomial (xs : List Int) : GF256[X] :=
  ofFn xs.length (fun i => ofInt xs[i])

theorem bytePolynomial_coeff (xs : List Int) (i : ℕ) :
    (bytePolynomial xs).coeff i = ofInt (xs.getD i 0) := by
  by_cases hi : i < xs.length
  · simp [bytePolynomial, hi]
  · have ge := Nat.le_of_not_gt hi
    simp [bytePolynomial, ge]

theorem bytePolynomial_set {xs : List Int} {n : ℕ} (hn : n < xs.length) (a : Int) (j : ℕ) :
    (bytePolynomial (xs.set n a)).coeff j =
      if j = n then ofInt a else (bytePolynomial xs).coeff j := by
  by_cases eq : j = n
  · subst j
    simp [bytePolynomial_coeff, List.getD_eq_getElem?_getD, hn]
  · simp [bytePolynomial_coeff, List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm eq), eq]

@[simp] theorem bytePolynomial_nil : bytePolynomial [] = 0 := rfl

@[simp] theorem bytePolynomial_one : bytePolynomial [1] = 1 := by
  apply Polynomial.ext
  intro i
  cases i <;> simp [bytePolynomial_coeff, List.getD_eq_getElem?_getD, coeff_one]

theorem bytePolynomial_degree_lt (xs : List Int) :
    (bytePolynomial xs).degree < (xs.length : WithBot ℕ) := ofFn_degree_lt _

def Canonical (xs : List Int) : Prop := xs.length = (bytePolynomial xs).degree.succ

@[simp] theorem canonical_nil : Canonical [] := by simp [Canonical]

@[simp] theorem canonical_one : Canonical [1] := by simp [Canonical]

theorem canonical_of_last {xs : List Int} (h : ofInt (xs.getD (xs.length - 1) 0) ≠ 0) :
    Canonical xs := by
  rw [← bytePolynomial_coeff] at h
  have ne : bytePolynomial xs ≠ 0 := fun pz => h (by simp [pz])
  have low := le_natDegree_of_ne_zero h
  have high := bytePolynomial_degree_lt xs
  rw [degree_eq_natDegree ne] at high
  have upper := WithBot.coe_lt_coe.mp high
  rw [Canonical, withBotSucc_degree_eq_natDegree_add_one ne]
  lia

theorem bytePolynomial_eq_of_coeff {xs ys : List Int} (h : ∀ i,
    ofInt (xs.getD i 0) = ofInt (ys.getD i 0)) : bytePolynomial xs = bytePolynomial ys := by
  apply Polynomial.ext
  intro i
  simpa only [bytePolynomial_coeff] using h i

theorem canonical_length_le {xs : List Int} {n : ℕ} (h : Canonical xs)
    (deg : (bytePolynomial xs).natDegree ≤ n) : xs.length ≤ n + 1 := by
  rw [h]
  exact WithBot.succ_le_succ (natDegree_le_iff_degree_le.mp deg)

theorem canonical_degree {xs : List Int} (h : Canonical xs) (ne : xs ≠ []) :
    (bytePolynomial xs).natDegree + 1 = xs.length := by
  have nz : bytePolynomial xs ≠ 0 := fun z => ne <| List.length_eq_zero_iff.mp
    (by simpa [Canonical, z] using h)
  exact (withBotSucc_degree_eq_natDegree_add_one nz).symm.trans h.symm

theorem canonical_leadingCoeff {xs : List Int} (h : Canonical xs) (ne : xs ≠ []) :
    (bytePolynomial xs).leadingCoeff = ofInt (xs.getD (xs.length - 1) 0) := by
  have eq := canonical_degree h ne
  rw [leadingCoeff, bytePolynomial_coeff, ← eq, Nat.add_sub_cancel]

end ReedSolomon
