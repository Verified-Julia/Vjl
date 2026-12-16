/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Polynomial.Reverse
import Mathlib.Algebra.Polynomial.BigOperators
import ReedSolomon.ForneyMath

open Finset Matrix

namespace ReedSolomon.PGZ

variable {F : Type*} [Field F] {e : ℕ}

def moment (point weight : Fin e → F) (j : ℕ) : F :=
  ∑ i, weight i * point i ^ j

def hankel (s : ℕ → F) (m : ℕ) : Matrix (Fin m) (Fin m) F :=
  fun i j => s (i.val + j.val + 1)

def powers (point : Fin e → F) (m : ℕ) : Matrix (Fin m) (Fin e) F :=
  fun i j => point j ^ i.val

theorem hankel_factor (point weight : Fin e → F) (m : ℕ) :
    hankel (moment point weight) m =
      powers point m * diagonal (fun i => weight i * point i) * (powers point m).transpose := by
  ext i j
  rw [Matrix.mul_apply]
  simp only [hankel, moment, Matrix.mul_diagonal, Matrix.transpose_apply, powers]
  apply sum_congr rfl
  intro k _
  simp only [pow_add, pow_one]
  ring

theorem nonsingular_at_error_count (point weight : Fin e → F) (distinct : Function.Injective point)
    (active : ∀ i, weight i ≠ 0) (nonzero : ∀ i, point i ≠ 0) :
    (hankel (moment point weight) e).det ≠ 0 := by
  have basis : powers point e = (vandermonde point).transpose := rfl
  have detV := det_vandermonde_ne_zero_iff.mpr distinct
  rw [hankel_factor, det_mul, det_mul, det_transpose, basis, det_transpose, det_diagonal]
  exact mul_ne_zero (mul_ne_zero detV (prod_ne_zero_iff.mpr
    (fun i _ => mul_ne_zero (active i) (nonzero i)))) detV

theorem singular_above_error_count (point weight : Fin e → F) {m : ℕ} (above : e < m) :
    (hankel (moment point weight) m).det = 0 := by
  let a := hankel (moment point weight) m
  have rankBound : a.rank ≤ e := by
    dsimp [a]
    rw [hankel_factor]
    exact (rank_mul_le_left ..).trans ((rank_mul_le_left ..).trans (rank_le_width _))
  by_contra nonzero
  have full := rank_mul_eq_right_of_isUnit_det a (1 : Matrix (Fin m) (Fin m) F)
    (isUnit_iff_ne_zero.mpr nonzero)
  have rankEq : a.rank = m := by simpa using full
  exact (Nat.not_le_of_lt above) (rankEq ▸ rankBound)

open Polynomial

noncomputable def characteristic (point : Fin e → F) : F[X] :=
  ∏ i, (X - C (point i))

theorem characteristic_monic (point : Fin e → F) : (characteristic point).Monic :=
  monic_prod_of_monic _ _ fun i _ => monic_X_sub_C (point i)

theorem characteristic_degree (point : Fin e → F) : (characteristic point).natDegree = e := by
  simp [characteristic, natDegree_prod _ _ (fun i _ => X_sub_C_ne_zero (point i))]

theorem characteristic_reverse (point : Fin e → F) :
    (characteristic point).reverse = errorLocator univ point := by
  have one : (1 : F[X]).reverse = 1 := by simpa only [C_1] using reverse_C (1 : F)
  have x : (X : F[X]).reverse = 1 := by simpa only [one_mul, one] using reverse_mul_X (1 : F[X])
  suffices h : ∀ s : Finset (Fin e), (∏ i ∈ s, (X - C (point i))).reverse = errorLocator s point by
    exact h univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp [errorLocator, one]
  | @insert i t hi ih =>
    rw [prod_insert hi, reverse_mul_of_domain, ih, errorLocator_erase _ _ (mem_insert_self i t),
      erase_insert hi, sub_eq_add_neg, ← map_neg, reverse_add_C]
    simp [sub_eq_add_neg, x]

private theorem lower_coefficients_at_root (point : Fin e → F) (i : Fin e) :
    ∑ j : Fin e, (characteristic point).coeff j * point i ^ j.val = -(point i ^ e) := by
  have root : (characteristic point).eval (point i) = 0 := by
    rw [characteristic, eval_prod]
    exact prod_eq_zero (mem_univ i) (by simp)
  rw [eval_eq_sum_range, characteristic_degree, sum_range_succ, Finset.sum_range] at root
  have top := (characteristic_monic point).coeff_natDegree
  rw [characteristic_degree] at top
  rw [top, one_mul] at root
  exact eq_neg_of_add_eq_zero_left root

theorem hankel_equation (point weight : Fin e → F) :
    (hankel (moment point weight) e).mulVec (fun j => (characteristic point).coeff j.val) =
      fun i => -(moment point weight (i.val + e + 1)) := by
  funext i
  simp only [Matrix.mulVec, dotProduct, hankel, moment, Finset.sum_mul]
  rw [Finset.sum_comm, ← Finset.sum_neg_distrib]
  apply sum_congr rfl
  intro k _
  calc
    ∑ j : Fin e, weight k * point k ^ (i.val + j.val + 1) * (characteristic point).coeff j.val =
        weight k * point k ^ (i.val+1) *
        ∑ j : Fin e, (characteristic point).coeff j.val * point k ^ j.val := by
      rw [mul_sum]
      apply sum_congr rfl
      intro j _
      simp only [pow_add, pow_one]
      ring
    _ = _ := by rw [lower_coefficients_at_root]; simp only [pow_add, pow_one]; ring

end ReedSolomon.PGZ
