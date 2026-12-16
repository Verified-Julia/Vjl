/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.PGZSpecs
import Mathlib.Data.Finset.Sort

open Polynomial Finset Matrix

noncomputable section

namespace ReedSolomon.PGZ

variable {s out : List Int} {d e : ℕ} {point weight : Fin e → GF256}

theorem Spectrum.matrix (h : Spectrum s point weight) (enough : 2*d ≤ s.length) :
    system s d = hankel (moment point weight) d := by
  apply Matrix.ext
  intro i j
  exact h.known (i.val+j.val) (by have := i.isLt; have := j.isLt; lia)

theorem Spectrum.regular (h : Spectrum s point weight) (enough : 2*e ≤ s.length) :
    (system s e).det ≠ 0 := by
  rw [h.matrix enough]
  exact nonsingular_at_error_count point weight h.distinct h.active h.nonzero

theorem Spectrum.singular (h : Spectrum s point weight) (enough : 2*d ≤ s.length) (above : e < d) :
    (system s d).det = 0 := by
  rw [h.matrix enough]
  exact singular_above_error_count point weight above

theorem Spectrum.solves (h : Spectrum s point weight) (enough : 2*e ≤ s.length) :
    (system s e).mulVec (fun j => (characteristic point).coeff j.val) = target s e := by
  rw [h.matrix enough, hankel_equation]
  funext i
  exact (h.known _ (by have := i.isLt; lia)).symm

theorem Attempt.exact {degree : Int} (a : Attempt s out degree) (h : Spectrum s point weight)
    (enough : 2*e ≤ s.length) (match_degree : degree = e) : bytePolynomial out = errorLocator univ point := by
  subst degree
  have ok := a.success.mpr (h.regular enough)
  have size := a.size ok
  rw [← characteristic_reverse point]
  apply Polynomial.ext
  intro k
  rcases k with _ | k
  · rw [coeff_zero_reverse, (characteristic_monic point).leadingCoeff]
    exact a.normalized ok
  by_cases hk : k+1 ≤ e
  · let j : Fin e := ⟨e-(k+1), by lia⟩
    have eq := a.solution ok _ (h.solves enough) j
    rw [coeff_reverse, characteristic_degree, revAt_le hk]
    have rev : e - j.val = k+1 := by dsimp [j]; lia
    simpa only [Int.toNat_natCast, rev] using eq
  · rw [coeff_eq_zero_of_natDegree_lt (p := (characteristic point).reverse)
      ((reverse_natDegree_le _).trans_lt (by rw [characteristic_degree]; lia)), bytePolynomial_coeff,
      List.getD_eq_default _ _ (by lia), ofInt_zero]

theorem Search.advance {degree : Int} (h : Search s degree) (pos : 0 < degree)
    (a : Attempt s [] degree) : Search s (degree-1) := by
  refine ⟨h.input, by lia, by have := h.upper; lia, ?_⟩
  intro e point weight enough spec
  have rem := h.remaining point weight enough spec
  by_contra! hle
  have eq : degree = e := by lia
  have nz : (system s degree.toNat).det ≠ 0 := by
    rw [eq, Int.toNat_natCast]
    exact spec.regular enough
  exact (a.success.mpr nz) rfl

theorem Search.found {degree : Int} (h : Search s degree) (a : Attempt s out degree) (ok : out ≠ []) :
    Located s out := by
  refine ⟨by have := h.upper; have := a.size ok; have := h.lower; lia, ?_⟩
  intro e point weight enough spec
  apply a.exact spec enough
  have rem := h.remaining point weight enough spec
  have upper : 2*degree.toNat ≤ s.length := by have := h.lower; have := h.upper; lia
  by_contra neq
  exact a.success.mp ok (spec.singular upper (by lia))

theorem Search.exhausted {degree : Int} (h : Search s degree) (done : degree ≤ 0) : Located s [1] := by
  refine ⟨by simp, ?_⟩
  intro e point weight enough spec
  have rem := h.remaining point weight enough spec
  obtain rfl : e = 0 := by lia
  simp [errorLocator]

private theorem sum_support {I M : Type*} [AddCommMonoid M] (t : Finset I)
    (enum : Fin t.card ≃ ↥t) (f : I → M) : ∑ i, f (enum i).val = ∑ j ∈ t, f j := by
  rw [enum.sum_comp (fun j => f j.val)]
  simp only [univ_eq_attach, sum_attach]

private theorem prod_support {I M : Type*} [CommMonoid M] (t : Finset I)
    (enum : Fin t.card ≃ ↥t) (f : I → M) : ∏ i, f (enum i).val = ∏ j ∈ t, f j := by
  rw [enum.prod_comp (fun j => f j.val)]
  simp only [univ_eq_attach, prod_attach]

theorem Located.locates {received : List Int} (h : Located s out) (typed : ByteWord received)
    (bound : received.length ≤ 255) : LocatesErrors received s out := by
  intro x bytes _ enough observed
  let t := errorSupport received x
  let enum := (t.orderIsoOfFin rfl).toEquiv
  let p := fun i => rsPoint (enum i).val
  let w := fun i => errorAmplitude received x (enum i).val
  have spec : Spectrum s p w := by
    refine ⟨(rsPoint_injective bound).comp (Subtype.val_injective.comp enum.injective),
      fun i => rsPoint_ne_zero _, fun i => errorAmplitude_ne_zero typed bytes (enum i).property, ?_⟩
    intro j hj
    rw [observed, errorSyndrome_coeff, if_pos hj]
    exact (sum_support t enum (fun i => errorAmplitude received x i * rsPoint i ^ (j+1))).symm
  rw [h.correct p w enough spec, errorLocator, errorLocator]
  exact prod_support t enum (fun i => 1 - C (rsPoint i) * X)

end ReedSolomon.PGZ
