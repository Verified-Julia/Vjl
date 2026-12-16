/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.LinearSystem
import Mathlib.Tactic

open Matrix Finset

noncomputable section

namespace ReedSolomon.Gauss

variable {F : Type*} [Field F] {n : ℕ}

def sourceRow (col pivot row : Fin n) : Fin n := if row = pivot then col else row

def act (a : Augmented F n) (col pivot : Fin n) (v : Fin n → F) (i : Fin n) : F :=
  let inv := (coefficients a pivot col)⁻¹
  if i = col then inv * v pivot
  else v (sourceRow col pivot i) - (coefficients a (sourceRow col pivot i) col * inv) * v pivot

def eliminate (a : Augmented F n) (col pivot : Fin n) : Augmented F n :=
  fun i j => act a col pivot (fun row => a row j) i

theorem act_injective (a : Augmented F n) {col pivot : Fin n}
    (nz : coefficients a pivot col ≠ 0) : Function.Injective (act a col pivot) := by
  intro v w eq
  have lead : v pivot = w pivot := by
    simpa [act, nz] using congrFun eq col
  funext i
  by_cases ip : i = pivot
  · exact ip ▸ lead
  by_cases ic : i = col
  · subst i
    simpa [act, sourceRow, Ne.symm ip, lead] using congrFun eq pivot
  · simpa [act, sourceRow, ip, ic, lead] using congrFun eq i

theorem eliminate_mulVec (a : Augmented F n) (col pivot : Fin n) (x : Fin n → F) :
    (coefficients (eliminate a col pivot)).mulVec x = act a col pivot ((coefficients a).mulVec x) := by
  funext i
  by_cases eq : i = col
  · simp [eq, coefficients, eliminate, act, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_assoc]
  · simp [eq, coefficients, eliminate, act, Matrix.mulVec, dotProduct, Finset.mul_sum, sub_mul,
      Finset.sum_sub_distrib, mul_assoc]

theorem equivalent_eliminate (a : Augmented F n) {col pivot : Fin n}
    (nz : coefficients a pivot col ≠ 0) : RowEquivalent a (eliminate a col pivot) := by
  have injective := act_injective a nz
  constructor
  · simp only [← isUnit_iff_ne_zero, ← Matrix.isUnit_iff_isUnit_det, ← Matrix.mulVec_injective_iff_isUnit]
    constructor
    · intro before x y eq
      rw [eliminate_mulVec, eliminate_mulVec] at eq
      exact before (injective eq)
    · intro after x y eq
      apply after
      rw [eliminate_mulVec, eliminate_mulVec, eq]
  · intro x
    rw [eliminate_mulVec]
    exact injective.eq_iff.symm

theorem reduced_eliminate {a : Augmented F n} {col pivot : Fin n}
    (before : ReducedThrough a col.val) (le : col ≤ pivot) (nz : coefficients a pivot col ≠ 0) :
    ReducedThrough (eliminate a col pivot) (col.val+1) := by
  intro j hj i
  change act a col pivot (fun row => coefficients a row j) i = _
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with lt | eq
  · have jp : j ≠ pivot := by intro h; subst j; exact (not_lt_of_ge le) lt
    have jc : j ≠ col := fun h => (Nat.ne_of_lt lt) (congrArg Fin.val h)
    by_cases ic : i = col
    · subst i
      simp [act, before j lt, Ne.symm jp, Ne.symm jc]
    by_cases ip : i = pivot
    · subst i
      simp [act, ic, sourceRow, before j lt, Ne.symm jp, Ne.symm jc]
    · simp [act, ic, sourceRow, ip, before j lt, Ne.symm jp]
  · have same : j = col := Fin.ext eq
    subst j
    by_cases ic : i = col
    · simp [act, ic, nz]
    · simp [act, ic, nz]

theorem singular_of_no_pivot {a : Augmented F n} {col : Fin n}
    (before : ReducedThrough a col.val) (zero : ∀ i ≥ col, coefficients a i col = 0) :
    (coefficients a).det = 0 := by
  let v : Fin n → F := fun j =>
    if j = col then 1 else if j < col then -(coefficients a j col) else 0
  apply (coefficients a).exists_mulVec_eq_zero_iff.mp
  refine ⟨v, fun h => (one_ne_zero : (1 : F) ≠ 0) (by simpa [v] using congrFun h col), ?_⟩
  funext i
  change ∑ j : Fin n, coefficients a i j * v j = 0
  have terms (j : Fin n) : coefficients a i j * v j =
      (if j = col then coefficients a i col else 0) +
      (if j = i ∧ i < col then -(coefficients a i col) else 0) := by
    by_cases jc : j = col
    · subst j
      by_cases ic : i = col <;> simp_all [v, eq_comm]
    by_cases lt : j < col
    · rw [before j lt i]
      by_cases ij : i = j <;> simp_all [v, eq_comm]
    · by_cases ij : i = j <;> simp [v, Ne.symm, *]
  simp_rw [terms, Finset.sum_add_distrib]
  by_cases ic : i < col
  · simp [ic]
  · simp [ic, zero _ (le_of_not_gt ic)]

end ReedSolomon.Gauss
