/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.FieldModel
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv

open Matrix Finset

noncomputable section

namespace ReedSolomon

abbrev Augmented (F : Type*) (n : ℕ) := Matrix (Fin n) (Fin (n+1)) F

def augmented (n : ℕ) (xs : List Int) : Augmented GF256 n :=
  fun i j => ofInt (xs.getD (i.val * (n+1) + j.val) 0)

def coefficients {F : Type*} {n : ℕ} (a : Augmented F n) : Matrix (Fin n) (Fin n) F :=
  fun i j => a i j.castSucc

def rightHandSide {F : Type*} {n : ℕ} (a : Augmented F n) : Fin n → F :=
  fun i => a i (Fin.last n)

structure ReducedSystem (matrix : List Int) (n : Int) (out : List Int) : Prop where
  success : out ≠ [] ↔ (coefficients (augmented n.toNat matrix)).det ≠ 0
  size : out ≠ [] → out.length = matrix.length
  solution : out ≠ [] → (coefficients (augmented n.toNat matrix)).mulVec
    (rightHandSide (augmented n.toNat out)) = rightHandSide (augmented n.toNat matrix)

namespace Gauss

variable {F : Type*} [Field F] {n : ℕ}

def ReducedThrough (a : Augmented F n) (k : ℕ) : Prop :=
  ∀ j : Fin n, j.val < k → ∀ i, coefficients a i j = if i = j then 1 else 0

structure RowEquivalent (a b : Augmented F n) : Prop where
  regular : (coefficients a).det ≠ 0 ↔ (coefficients b).det ≠ 0
  solutions : ∀ x, (coefficients a).mulVec x = rightHandSide a ↔
    (coefficients b).mulVec x = rightHandSide b

theorem RowEquivalent.trans {a b c : Augmented F n} (ab : RowEquivalent a b) (bc : RowEquivalent b c) :
    RowEquivalent a c := ⟨ab.regular.trans bc.regular, fun x => (ab.solutions x).trans (bc.solutions x)⟩

theorem ReducedThrough.full {a : Augmented F n} (h : ReducedThrough a n) : coefficients a = 1 := by
  ext i j
  simpa only [Matrix.one_apply] using h j j.isLt i

end Gauss

end ReedSolomon
