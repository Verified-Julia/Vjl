/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Words
import ReedSolomon.GaussianCells
import Mathlib.LinearAlgebra.Vandermonde

open Polynomial Matrix Finset Vjl

noncomputable section

namespace ReedSolomon

def rootPositions (locator : List Int) (n : ℕ) : List Int :=
  ((List.range n).filter (fun j => (bytePolynomial locator).eval (alpha ^ j)⁻¹ = 0)).map
    (fun j : ℕ => (j : Int) + 1)

theorem rootPositions_succ (locator : List Int) (n : ℕ) :
    rootPositions locator (n+1) =
      if (bytePolynomial locator).eval (alpha ^ n)⁻¹ = 0 then rootPositions locator n ++ [((n : Int)+1)]
      else rootPositions locator n := by
  by_cases root : (bytePolynomial locator).eval (alpha ^ n)⁻¹ = 0 <;>
    simp [rootPositions, List.range_succ, root]

theorem rootPositions_mem {locator : List Int} {n : ℕ} {a : Int} :
    a ∈ rootPositions locator n ↔ ∃ j < n, (bytePolynomial locator).eval (alpha ^ j)⁻¹ = 0 ∧ (j : Int) + 1 = a := by
  simp [rootPositions, and_assoc]

theorem rootPositions_nodup (locator : List Int) (n : ℕ) : (rootPositions locator n).Nodup := by
  unfold rootPositions
  apply List.Nodup.map (f := fun x : ℕ => (x : Int) + 1) (fun x y h => by lia)
  exact (List.nodup_range).filter _

def ValidPositions (pos : List Int) (n : ℕ) : Prop :=
  pos.Nodup ∧ ∀ z ∈ pos, 1 ≤ z ∧ z ≤ n

theorem rootPositions_valid (locator : List Int) (n : ℕ) : ValidPositions (rootPositions locator n) n := by
  refine ⟨rootPositions_nodup .., ?_⟩
  intro z hz
  obtain ⟨j, hj, _, rfl⟩ := rootPositions_mem.mp hz
  exact ⟨by lia, by lia⟩

theorem rootPositions_length (locator : List Int) (n : ℕ) : (rootPositions locator n).length ≤ n := by
  simpa [rootPositions] using List.length_filter_le (fun j => decide ((bytePolynomial locator).eval (alpha ^ j)⁻¹ = 0)) (List.range n)

def positionIndex {pos : List Int} {n : ℕ} (h : ValidPositions pos n) (j : Fin pos.length) : Fin n :=
  ⟨(pos.get j - 1).toNat, by have bounds := h.2 _ (List.get_mem pos j); lia⟩

theorem positionIndex_injective {pos : List Int} {n : ℕ} (h : ValidPositions pos n) :
    Function.Injective (positionIndex h) := by
  intro i j eq
  have hi := h.2 _ (List.get_mem pos i)
  have hj := h.2 _ (List.get_mem pos j)
  have ind := congrArg Fin.val eq
  change (pos.get i-1).toNat = (pos.get j-1).toNat at ind
  exact List.nodup_iff_injective_get.mp h.1 (by lia)

theorem positionIndex_value {pos : List Int} {n : ℕ} (h : ValidPositions pos n) (j : Fin pos.length) :
    ((positionIndex h j).val : Int) + 1 = pos.get j := by
  have hp := h.2 _ (List.get_mem pos j)
  simp only [positionIndex]
  lia

theorem roots_are_support {received original locator : List Int} (hn : received.length ≤ 255)
    (located : bytePolynomial locator = errorLocator (errorSupport received original) rsPoint)
    (i : Fin received.length) :
    (i.val : Int) + 1 ∈ rootPositions locator received.length ↔ i ∈ errorSupport received original := by
  rw [rootPositions_mem]
  constructor
  · rintro ⟨j, hj, root, val⟩
    have eq : j = i.val := by lia
    subst j
    rw [located] at root
    obtain ⟨l, hl, he⟩ := (errorLocator_root_iff _ _ (rsPoint_ne_zero i)).mp root
    exact (rsPoint_injective hn he) ▸ hl
  · intro hi
    exact ⟨i.val, i.isLt, located ▸ (errorLocator_root_iff _ _ (rsPoint_ne_zero i)).mpr ⟨i, hi, rfl⟩, rfl⟩

def pointsEquiv {received original locator pos : List Int} (hn : received.length ≤ 255)
    (located : bytePolynomial locator = errorLocator (errorSupport received original) rsPoint)
    (roots : pos = rootPositions locator received.length) (h : ValidPositions pos received.length) :
    Fin pos.length ≃ (errorSupport received original : Type) := by
  let f (j : Fin pos.length) : (errorSupport received original : Type) :=
    ⟨positionIndex h j, (roots_are_support hn located _).mp
      ((positionIndex_value h j) ▸ (roots ▸ List.get_mem pos j))⟩
  apply Equiv.ofBijective f
  constructor
  · intro i j eq
    exact positionIndex_injective h (congrArg Subtype.val eq)
  · intro i
    have mem := (roots_are_support hn located i.val).mpr i.property
    rw [← roots] at mem
    obtain ⟨j, hj⟩ := List.mem_iff_get.mp mem
    refine ⟨j, Subtype.ext (Fin.ext ?_)⟩
    change (pos.get j - 1).toNat = i.val.val
    rw [hj, Int.add_sub_cancel, Int.toNat_natCast]

theorem roots_card {received original locator : List Int} (hn : received.length ≤ 255)
    (located : bytePolynomial locator = errorLocator (errorSupport received original) rsPoint) :
    (rootPositions locator received.length).length = (errorSupport received original).card := by
  simpa using Fintype.card_congr (pointsEquiv hn located rfl (rootPositions_valid ..))

def positionPoint (pos : List Int) (j : Fin pos.length) : GF256 := alpha ^ (pos.get j - 1).toNat

def magnitudeMatrix (pos : List Int) : Matrix (Fin pos.length) (Fin pos.length) GF256 :=
  fun i j => positionPoint pos j ^ (i.val + 1)

theorem magnitudeMatrix_nonsingular {pos : List Int} {n : ℕ} (valid : ValidPositions pos n) (hn : n ≤ 255) :
    (magnitudeMatrix pos).det ≠ 0 := by
  have inj : Function.Injective (positionPoint pos) :=
    (rsPoint_injective hn).comp (positionIndex_injective valid)
  have fact : magnitudeMatrix pos = (vandermonde (positionPoint pos)).transpose * diagonal (positionPoint pos) := by
    ext i j
    simp [magnitudeMatrix, mul_diagonal, pow_succ]
  rw [fact, det_mul, det_transpose, det_diagonal]
  exact mul_ne_zero (det_vandermonde_ne_zero_iff.mpr inj)
    (prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ alpha_ne_zero)

def magnitudeEntry (pos syndromes : List Int) (row col : Int) : GF256 :=
  if col = (pos.length : Int)+1 then ofInt syndromes⟦row⟧ else
    alpha ^ ((pos⟦col⟧-1).toNat * row.toNat)

structure MagnitudeMatrixResult (pos syndromes matrix : List Int) : Prop where
  size : matrix.length = pos.length * (pos.length + 1)
  values : MatrixPrefix matrix pos.length (pos.length+1) 1 (magnitudeEntry pos syndromes)

theorem MagnitudeMatrixResult.coefficients {p s m : List Int} (h : MagnitudeMatrixResult p s m) :
    coefficients (augmented p.length m) = magnitudeMatrix p := by
  apply Matrix.ext
  intro i j
  have iv := i.isLt
  have jv := j.isLt
  rw [ReedSolomon.coefficients, augmented_nat_cell]
  rw [h.values _ _ (by lia) (by lia) (by lia) (by simp) (Or.inl (by lia))]
  simp [magnitudeEntry, magnitudeMatrix, positionPoint, idx, Fin.val_castSucc, jv.ne, pow_mul]

theorem MagnitudeMatrixResult.rhs {p s m : List Int} (h : MagnitudeMatrixResult p s m) (i : Fin p.length) :
    rightHandSide (augmented p.length m) i = ofInt (s.getD i.val 0) := by
  have iv := i.isLt
  rw [rightHandSide, augmented_nat_cell]
  rw [h.values _ _ (by lia) (by lia) (by simp) (by simp) (Or.inl (by lia))]
  simp [magnitudeEntry, idx]

theorem true_magnitudes {received original locator pos s matrix : List Int}
    (hn : received.length ≤ 255) (valid : ValidPositions pos received.length)
    (located : bytePolynomial locator = errorLocator (errorSupport received original) rsPoint)
    (roots : pos = rootPositions locator received.length) (enough : pos.length ≤ s.length)
    (observed : bytePolynomial s = errorSyndrome (errorSupport received original) rsPoint
      (errorAmplitude received original) s.length) (built : MagnitudeMatrixResult pos s matrix) :
    (coefficients (augmented pos.length matrix)).mulVec
      (fun j => errorAmplitude received original (positionIndex valid j)) =
      rightHandSide (augmented pos.length matrix) := by
  rw [built.coefficients]
  funext i
  rw [built.rhs, ← bytePolynomial_coeff, observed, errorSyndrome_coeff, if_pos (i.isLt.trans_le enough)]
  let e := pointsEquiv hn located roots valid
  change ∑ j : Fin pos.length, positionPoint pos j ^ (i.val + 1) *
    errorAmplitude received original (positionIndex valid j) = _
  rw [← Finset.sum_coe_sort (errorSupport received original)]
  apply Fintype.sum_equiv e
  intro j
  exact mul_comm _ _

end ReedSolomon
