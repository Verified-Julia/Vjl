/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Search
import Schoof.Division
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

open Schoof.Specs renaming coefficients → specCoefficients
open Schoof.Specs renaming modulus → specModulus
open Schoof.Specs renaming representative → specRepresentative
open Schoof.Specs renaming reduce → specReduce
open Schoof.Specs renaming powmod → specPowmod
open Schoof.Specs renaming division_coefficients → specDivision
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial
open WeierstrassCurve Affine
namespace Schoof

section Powers

variable {q : ℕ} [Fact q.Prime] {F R : Int} {g : List Int}

theorem power_member (modulus : Modulus q F R g) {a : List Int} (member : Member q F R g a) (n : Int) :
    Member q F R g (specReduce (specModulus a) (specPowmod (specCoefficients (specRepresentative a)) n
      (specCoefficients (specModulus a)) a⟦1⟧)) ∧
    cls q g (specReduce (specModulus a) (specPowmod (specCoefficients (specRepresentative a)) n
      (specCoefficients (specModulus a)) a⟦1⟧)) = cls q g a ^ n.toNat := by
  obtain ⟨c, _, _, rfl⟩ := member
  simp only [modulus_cons, representative_cons, coefficients_cons, idx_head, cls_cons]
  obtain ⟨value, canonical⟩ := powmod_total q modulus.canonical modulus.nonempty c n
  obtain ⟨member, cls_value⟩ := reduce_member modulus canonical.reduced
  refine ⟨member, ?_⟩
  rw [cls_value, value, ← map_pow, AdjoinRoot.mk_eq_mk]
  have split := EuclideanDomain.div_add_mod (toPoly q c ^ n.toNat) (toPoly q g)
  exact ⟨-(toPoly q c ^ n.toNat / toPoly q g), by linear_combination split⟩

end Powers

section Units

variable {q : ℕ} [Fact q.Prime] {A B : ZMod q}

theorem cubic_unit [(curve A B).IsElliptic] {ℓ : ℕ} (odd : Odd ℓ) {h : (ZMod q)[X]}
    (divides : h ∣ (curve A B).preΨ ℓ) : IsUnit (AdjoinRoot.mk h (X ^ 3 + C A * X + C B)) := by
  classical
  refine unit_of_evaluations (K := AlgebraicClosure (ZMod q)) fun ev zero => ?_
  have composite : ev.comp (AdjoinRoot.of h) = algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) :=
    Subsingleton.elim _ _
  have first := RingHom.congr_fun composite A
  have second := RingHom.congr_fun composite B
  rw [RingHom.comp_apply] at first second
  have root := evaluation_root divides ev
  simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C, first, second] at zero
  have same : curve (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) A)
      (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) B) = ((curve A B)⁄(AlgebraicClosure (ZMod q))) :=
    curve_eq rfl rfl
  have elliptic : (curve (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) A)
      (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) B)).IsElliptic := by
    rw [same]
    exact inferInstanceAs ((curve A B).map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)))).IsElliptic
  have equation : (curve (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) A)
      (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) B)).Equation (ev (AdjoinRoot.root h)) 0 := by
    rw [equation_iff]
    linear_combination -zero
  have nonsingular := equation_iff_nonsingular.mp equation
  have polynomial : (curve (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) A)
      (algebraMap (ZMod q) (AlgebraicClosure (ZMod q)) B)).preΨ ℓ =
      ((curve A B).preΨ ℓ).map (algebraMap (ZMod q) (AlgebraicClosure (ZMod q))) := by
    rw [same]
    exact WeierstrassCurve.map_preΨ _ _ _
  have torsion := Vjl.DivisionPolynomials.torsion_of_root nonsingular odd (by rw [polynomial]; exact root)
  have double : (2 : ℕ) • Point.some _ _ nonsingular = 0 := by
    rw [two_nsmul]
    exact Point.add_of_Y_eq rfl (by simp [negY])
  obtain ⟨k, rfl⟩ := odd
  rw [add_nsmul, mul_nsmul', smul_comm, double, nsmul_zero, zero_add, one_nsmul] at torsion
  exact Point.some_ne_zero _ torsion

end Units

section Division

variable (q : ℕ) [NeZero q] (a b : Int)

theorem division_dvd {ℓ : ℕ} {h : (ZMod q)[X]} (divides : h ∣ toPoly q (specDivision a b ℓ q)) :
    h ∣ (curve (a : ZMod q) (b : ZMod q)).preΨ ℓ := by
  rw [preΨ_ofNat, ← (division_total q a b ℓ).2.2]
  exact divides

end Division

end Schoof
