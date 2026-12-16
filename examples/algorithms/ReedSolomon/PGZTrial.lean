/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.PGZSpecs
import ReedSolomon.GaussianReduction

open Vjl Matrix Polynomial

namespace ReedSolomon.PGZ

private theorem indexed_coeff (s : List Int) (i j : Nat) :
    ofInt s⟦((i:Int)+1) + ((j:Int)+1) - 1⟧ = (bytePolynomial s).coeff (i+j) := by
  rw [bytePolynomial_coeff]
  unfold idx
  apply congrArg (fun t => ofInt (s.getD t 0))
  lia

theorem HankelPrefix.finish {s mat : List Int} {n i : Int} (hn : 0 ≤ n) (past : n < i)
    (built : HankelPrefix s mat n i 1) :
    coefficients (augmented n.toNat mat) = system s n.toNat ∧
      rightHandSide (augmented n.toNat mat) = target s n.toNat := by
  have cell (r : Fin n.toNat) (j : Fin (n.toNat+1)) :
      augmented n.toNat mat r j = (bytePolynomial s).coeff (r.val + j.val) := by
    rw [augmented_cell _ hn]
    have hr := r.isLt
    have hj := j.isLt
    rw [built _ _ (by lia) (by lia) (by lia) (by lia) (Or.inl (by lia))]
    exact indexed_coeff s _ _
  exact ⟨Matrix.ext (fun r j => cell r j.castSucc), funext (fun r => cell r (Fin.last n.toNat))⟩

theorem reversed_solution {s solution locator : List Int} {degree width j : Int}
    (h : Reversed s solution locator degree width j) (done : degree < j)
    (v : Fin degree.toNat → GF256) (solves : (system s degree.toNat).mulVec v = target s degree.toNat)
    (q : Fin degree.toNat) : (bytePolynomial locator).coeff (degree.toNat - q.val) = v q := by
  have injective := Matrix.mulVec_injective_iff_isUnit.mpr
    ((system s degree.toNat).isUnit_iff_isUnit_det.mpr (isUnit_iff_ne_zero.mpr h.regular))
  have eq := congrFun (injective (h.solves.trans solves.symm)) q
  have qlt := q.isLt
  have hn := h.input.2.1
  have digit := h.built (degree - q.val) (by lia) (by lia)
  have index : (degree - (q.val : Int)).toNat = degree.toNat - q.val := by lia
  rw [index] at digit
  rw [digit, ← eq, rightHandSide, augmented_cell _ (by lia)]
  unfold Cell
  congr 2
  simp only [Fin.val_last, Int.toNat_of_nonneg (by lia : 0 ≤ degree), Int.add_sub_cancel]
  rw [h.stride]
  ring

theorem reversed_bound {d w j : Int} (stride : w = d+1) (lo : 1 ≤ j) (hi : j ≤ d) :
    1 ≤ (w-j)*w ∧ (w-j)*w ≤ d*(d+1) := by
  subst w
  have h := matrix_index (n := d) (r := d+1-j) (j := d+1) (by lia) (by lia) (by lia) (by lia)
  have eq : (d+1-j-1)*(d+1)+(d+1) = (d+1-j)*(d+1) := by ring
  rwa [eq] at h

end ReedSolomon.PGZ
