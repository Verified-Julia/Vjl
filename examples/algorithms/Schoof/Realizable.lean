/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Schoof
import Schoof.Polynomials
import Vjl.Proof.Logic.Verify

open Schoof.Specs renaming coefficients → specCoefficients
open Schoof.Specs renaming polyrem → specRem
open Schoof.Specs renaming modulus → specModulus
open Schoof.Specs renaming representative → specRepresentative
open Schoof.Specs renaming reduce → specReduce
open Schoof.Specs renaming residue → specResidue
open Schoof.Specs renaming residue_modulus → specResidueModulus
open Schoof.Specs renaming addmod → specAdd
open Schoof.Specs renaming scalemod → specScale
open Schoof.Specs renaming mulmod → specMul
open Schoof.Specs renaming powcoeffs → specPow
open Schoof.Specs renaming polygcd → specGcd
open Schoof.Specs renaming canonical → specCanonical
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial
namespace Schoof

theorem modulus_head {a : List Int} (long : (4 : Int) ≤ a.length) : (specModulus a)⟦1⟧ = a⟦1⟧ := by
  match a, long with
  | _ :: _ :: _ :: _ :: _, _ => rfl

theorem reduce_realized {h : List Int} (modulus : specResidueModulus h) (x : List Int) :
    Specs.reduce.ok h x ∧ (View.list View.big).ok (specReduce h x) := by
  have long := modulus.2.1.1
  have bound := modulus.2.1.2
  have large : 2 ≤ h⟦1⟧ := modulus.1.2.1
  have count := coefficients_cast (f := h) (by lia)
  have nonempty : specCoefficients h ≠ [] := by
    intro nil
    rw [nil] at count
    simp only [List.length_nil, Nat.cast_zero] at count
    lia
  have short := rem_short h⟦1⟧ large nonempty x
  have half : 2 * IntTy.i64.max.tdiv 2 ≤ IntTy.i64.max := by decide
  have low : IntTy.i64.min ≤ 0 := by decide
  refine ⟨⟨Or.inr ⟨le_rfl, by lia⟩, ⟨le_rfl, by lia⟩,
    rem_defined _ large _ _⟩, fun _ _ => trivial, ?_⟩
  have total : ((specReduce h x).length : Int) =
      4 + (specCoefficients h).length + (specRem x (specCoefficients h) h⟦1⟧).length := by
    simp only [specReduce, List.length_append, length_slice, List.length_cons, List.length_nil]
    lia
  exact ⟨by lia, by lia⟩

structure ResidueFacts (a : List Int) : Prop where
  long : (4 : Int) ≤ a.length
  large : 2 ≤ a⟦1⟧
  modulus_defined : Specs.modulus.ok a
  representative_defined : Specs.representative.ok a
  modulus : specResidueModulus (specModulus a)

theorem residue_facts {a : List Int} (holds : specResidue a) : ResidueFacts a where
  long := holds.1
  large := by
    have large : 2 ≤ (specModulus a)⟦1⟧ := holds.2.2.1.2.1.2.1
    rwa [modulus_head holds.1] at large
  modulus_defined := holds.2.2.1.1
  representative_defined := holds.2.2.2.1.1
  modulus := holds.2.2.1.2

theorem realize_prime_field : lib_Nemo_GF__i64.Realizable := by
  intro args heap hpre
  dsimp only [lib_Nemo_GF__i64.spec, lib_Nemo_GF__i64.requires, lib_Nemo_GF__i64.ensures] at hpre ⊢
  obtain ⟨p, arguments, valid, _⟩ := hpre
  exact ⟨_, heap, p, (p, 0), arguments, valid, rfl, ⟨trivial, trivial⟩, Frame.refl .., rfl⟩

theorem realize_polynomial_ring : lib_AbstractAlgebra_polynomial_ring__FqField__Symbol__kw_cached_bool.Realizable := by
  intro args heap hpre
  dsimp only [lib_AbstractAlgebra_polynomial_ring__FqField__Symbol__kw_cached_bool.spec, lib_AbstractAlgebra_polynomial_ring__FqField__Symbol__kw_cached_bool.requires, lib_AbstractAlgebra_polynomial_ring__FqField__Symbol__kw_cached_bool.ensures] at hpre ⊢
  obtain ⟨field, s, cached, arguments, valid_field, valid_s, valid_cached, _⟩ := hpre
  refine ⟨_, heap, field, s, cached, ((field.1, field.2, 0), [field.1, field.2, 0, 0, 1]), arguments,
    valid_field, valid_s, valid_cached, rfl, ⟨⟨trivial, trivial, trivial⟩, fun _ _ => trivial, ?_⟩,
    Frame.refl .., rfl, rfl, rfl⟩
  refine ⟨?_, ?_⟩ <;> simp only [List.length_cons, List.length_nil] <;> decide

theorem realize_power : lib_op_pow__FqPolyRingElem__i64.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_pow__FqPolyRingElem__i64.spec, lib_op_pow__FqPolyRingElem__i64.requires, lib_op_pow__FqPolyRingElem__i64.ensures] at hpre ⊢
  obtain ⟨f, n, arguments, valid_f, valid_n, ring, nonnegative, bounded⟩ := hpre
  have long := ring.1
  have nonzero : f⟦1⟧ ≠ 0 := by have := ring.2.1; lia
  refine ⟨_, heap, f, n, _, arguments, valid_f, valid_n, rfl, ?_, Frame.refl .., ⟨le_rfl, by lia⟩, pow_defined _ nonzero _ _, in_ring_defined long _, rfl⟩
  have length := pow_length (Specs.coefficients f) n f⟦1⟧
  have cast : ((n.toNat * (Specs.coefficients f).length : Nat) : Int) =
      n * ((f.length : Int) - 3) := by
    rw [Nat.cast_mul, Int.toNat_of_nonneg nonnegative, coefficients_cast long]
  exact ring_result_valid f (by lia)

theorem realize_scale : lib_op_mul__FqFieldElem__FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_mul__FqFieldElem__FqPolyRingElem.spec, lib_op_mul__FqFieldElem__FqPolyRingElem.requires, lib_op_mul__FqFieldElem__FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨a, f, arguments, valid_a, valid_f, ring, _⟩ := hpre
  have long := ring.1
  have nonzero : f⟦1⟧ ≠ 0 := by have := ring.2.1; lia
  refine ⟨_, heap, a, f, _, arguments, valid_a, valid_f, rfl, ?_, Frame.refl .., ⟨le_rfl, by lia⟩, scale_defined _ nonzero _ _, in_ring_defined long _, rfl⟩
  have length := scale_length a.2.2 (Specs.coefficients f) f⟦1⟧
  have := coefficients_cast long
  have := valid_f.2.2
  exact ring_result_valid f (by lia)

theorem realize_sum : lib_op_add__FqPolyRingElem__FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_add__FqPolyRingElem__FqPolyRingElem.spec, lib_op_add__FqPolyRingElem__FqPolyRingElem.requires, lib_op_add__FqPolyRingElem__FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨f, g, arguments, valid_f, valid_g, same⟩ := hpre
  have long := same.1.1
  have nonzero : f⟦1⟧ ≠ 0 := by have := same.1.2.1; lia
  refine ⟨_, heap, f, g, _, arguments, valid_f, valid_g, rfl, ?_, Frame.refl .., ⟨le_rfl, by lia⟩, add_defined _ nonzero _ _, in_ring_defined long _, rfl⟩
  have length := add_length (Specs.coefficients f) (Specs.coefficients g) f⟦1⟧
  have := coefficients_cast long
  have := coefficients_cast same.2.1.1
  have := valid_f.2.2
  have := valid_g.2.2
  exact ring_result_valid f (by lia)

theorem realize_shift : lib_op_add__FqPolyRingElem__FqFieldElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_add__FqPolyRingElem__FqFieldElem.spec, lib_op_add__FqPolyRingElem__FqFieldElem.requires, lib_op_add__FqPolyRingElem__FqFieldElem.ensures] at hpre ⊢
  obtain ⟨f, a, arguments, valid_f, valid_a, ring, _⟩ := hpre
  have long := ring.1
  have nonzero : f⟦1⟧ ≠ 0 := by have := ring.2.1; lia
  refine ⟨_, heap, f, a, _, arguments, valid_f, valid_a, rfl, ?_, Frame.refl .., ⟨le_rfl, by lia⟩, add_defined _ nonzero _ _, in_ring_defined long _, rfl⟩
  have length := add_length (Specs.coefficients f) [a.2.2] f⟦1⟧
  have := coefficients_cast long
  have := valid_f.2.2
  have room : (4 : Int) ≤ IntTy.i64.max := by decide
  simp only [List.length_cons, List.length_nil] at length
  exact ring_result_valid f (by lia)

theorem realize_difference : lib_op_sub__FqPolyRingElem__FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_sub__FqPolyRingElem__FqPolyRingElem.spec, lib_op_sub__FqPolyRingElem__FqPolyRingElem.requires, lib_op_sub__FqPolyRingElem__FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨f, g, arguments, valid_f, valid_g, same⟩ := hpre
  have long := same.1.1
  have nonzero : f⟦1⟧ ≠ 0 := by have := same.1.2.1; lia
  refine ⟨_, heap, f, g, _, arguments, valid_f, valid_g, rfl, ?_, Frame.refl .., ⟨le_rfl, by lia⟩, sub_defined _ nonzero _ _, in_ring_defined long _, rfl⟩
  have length := sub_length (Specs.coefficients f) (Specs.coefficients g) f⟦1⟧
  have := coefficients_cast long
  have := coefficients_cast same.2.1.1
  have := valid_f.2.2
  have := valid_g.2.2
  exact ring_result_valid f (by lia)

theorem realize_power_modulo : lib_powermod__FqPolyRingElem__i64__FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_powermod__FqPolyRingElem__i64__FqPolyRingElem.spec, lib_powermod__FqPolyRingElem__i64__FqPolyRingElem.requires, lib_powermod__FqPolyRingElem__i64__FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨f, n, g, arguments, valid_f, valid_n, valid_g, same, _, divisor⟩ := hpre
  have long := same.1.1
  have large : 2 ≤ f⟦1⟧ := same.1.2.1
  have modulus := coefficients_cast same.2.1.1
  have nonempty : Specs.coefficients g ≠ [] := by
    intro nil
    rw [nil] at modulus
    simp only [List.length_nil] at modulus
    lia
  refine ⟨_, heap, f, n, g, _, arguments, valid_f, valid_n, valid_g, rfl, ?_, Frame.refl ..,
    ⟨le_rfl, by lia⟩, powmod_defined _ large _ _ _,
    in_ring_defined long _, rfl⟩
  have length := powmod_length f⟦1⟧ large nonempty (Specs.coefficients f) n
  have := valid_g.2.2
  exact ring_result_valid f (by lia)

theorem realize_common_divisor : lib_gcd__FqPolyRingElem__FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_gcd__FqPolyRingElem__FqPolyRingElem.spec, lib_gcd__FqPolyRingElem__FqPolyRingElem.requires, lib_gcd__FqPolyRingElem__FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨f, g, arguments, valid_f, valid_g, same⟩ := hpre
  have long := same.1.1
  have large : 2 ≤ f⟦1⟧ := same.1.2.1
  refine ⟨_, heap, f, g, _, arguments, valid_f, valid_g, rfl, ?_, Frame.refl .., ⟨le_rfl, by lia⟩, gcd_defined _ large _ _, in_ring_defined long _, rfl⟩
  have length := gcd_length f⟦1⟧ large (Specs.coefficients f)
    (Specs.coefficients g)
  have := coefficients_cast long
  have := coefficients_cast same.2.1.1
  have := valid_f.2.2
  have := valid_g.2.2
  exact ring_result_valid f (by lia)

theorem realize_degree : lib_AbstractAlgebra_degree__FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_AbstractAlgebra_degree__FqPolyRingElem.spec, lib_AbstractAlgebra_degree__FqPolyRingElem.requires, lib_AbstractAlgebra_degree__FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨f, arguments, valid_f, ring⟩ := hpre
  have long := ring.1
  have low : IntTy.i64.min ≤ -1 := by decide
  have := valid_f.2.2
  exact ⟨_, heap, f, _, arguments, valid_f, rfl, ⟨by lia, by lia⟩, Frame.refl .., rfl⟩

theorem realize_residue_ring : lib_AbstractAlgebra_residue_ring__FqPolyRing__FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_AbstractAlgebra_residue_ring__FqPolyRing__FqPolyRingElem.spec, lib_AbstractAlgebra_residue_ring__FqPolyRing__FqPolyRingElem.requires, lib_AbstractAlgebra_residue_ring__FqPolyRing__FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨ring, h, arguments, valid_ring, valid_h, poly, size, _⟩ := hpre
  have large : 2 ≤ h⟦1⟧ := poly.2.1
  have long : (h.length : Int) ≥ 3 := poly.1
  have valid : (View.list View.big).ok
      (Specs.in_ring h
        (Specs.monic (Specs.coefficients h) h⟦1⟧)) := by
    have length := monic_length (Specs.coefficients h) h⟦1⟧
    have := coefficients_cast long
    have := valid_h.2.2
    exact ring_result_valid h (by lia)
  exact ⟨_, heap, ring, h, (_, _), arguments, valid_ring, valid_h, rfl, ⟨valid, valid⟩, Frame.refl ..,
    ⟨⟨le_rfl, by lia⟩, monic_defined _ large _, in_ring_defined long _, rfl⟩, rfl⟩

theorem realize_residue_class : lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.spec, lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.requires, lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨quotient, f, arguments, valid_quotient, valid_f, modulus, _⟩ := hpre
  obtain ⟨defined, valid⟩ := reduce_realized modulus (Specs.coefficients f)
  exact ⟨_, heap, quotient, f, _, arguments, valid_quotient, valid_f, rfl, valid, Frame.refl ..,
    defined, rfl⟩

theorem realize_lift : lib_AbstractAlgebra_lift__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_AbstractAlgebra_lift__EuclideanRingResidueRingElem_FqPolyRingElem.spec, lib_AbstractAlgebra_lift__EuclideanRingResidueRingElem_FqPolyRingElem.requires, lib_AbstractAlgebra_lift__EuclideanRingResidueRingElem_FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨a, arguments, valid_a, holds⟩ := hpre
  have facts := residue_facts holds
  refine ⟨_, heap, a, _, arguments, valid_a, rfl, ⟨fun _ _ => trivial, ?_⟩, Frame.refl ..,
    facts.representative_defined, rfl⟩
  have bound := valid_a.2.2
  have low : IntTy.i64.min ≤ 0 := by decide
  have short : ((specRepresentative a).length : Int) ≤ a.length := by
    simp only [specRepresentative, List.length_append, length_slice]
    lia
  exact ⟨by lia, by lia⟩

theorem realize_residue_negation : lib_op_neg__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_neg__EuclideanRingResidueRingElem_FqPolyRingElem.spec, lib_op_neg__EuclideanRingResidueRingElem_FqPolyRingElem.requires, lib_op_neg__EuclideanRingResidueRingElem_FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨a, arguments, valid_a, holds⟩ := hpre
  have facts := residue_facts holds
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  obtain ⟨defined, valid⟩ := reduce_realized facts.modulus
    (Specs.submod [] (specCoefficients (specRepresentative a)) a⟦1⟧)
  exact ⟨_, heap, a, _, arguments, valid_a, rfl, valid, Frame.refl .., facts.modulus_defined,
    facts.representative_defined, ⟨le_rfl, by have := facts.long; lia⟩,
    sub_defined _ nonzero _ _, defined, rfl⟩

theorem realize_residue_sum : lib_op_add__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_add__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.spec, lib_op_add__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.requires, lib_op_add__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, same⟩ := hpre
  have facts := residue_facts same.1
  have other := residue_facts same.2.1
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  obtain ⟨defined, valid⟩ := reduce_realized facts.modulus
    (Specs.addmod (specCoefficients (specRepresentative a))
      (specCoefficients (specRepresentative b)) a⟦1⟧)
  exact ⟨_, heap, a, b, _, arguments, valid_a, valid_b, rfl, valid, Frame.refl .., facts.modulus_defined,
    facts.representative_defined, other.representative_defined,
    ⟨le_rfl, by have := facts.long; lia⟩, add_defined _ nonzero _ _, defined, rfl⟩

theorem realize_residue_difference : lib_op_sub__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_sub__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.spec, lib_op_sub__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.requires, lib_op_sub__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, same⟩ := hpre
  have facts := residue_facts same.1
  have other := residue_facts same.2.1
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  obtain ⟨defined, valid⟩ := reduce_realized facts.modulus
    (Specs.submod (specCoefficients (specRepresentative a))
      (specCoefficients (specRepresentative b)) a⟦1⟧)
  exact ⟨_, heap, a, b, _, arguments, valid_a, valid_b, rfl, valid, Frame.refl .., facts.modulus_defined,
    facts.representative_defined, other.representative_defined,
    ⟨le_rfl, by have := facts.long; lia⟩, sub_defined _ nonzero _ _, defined, rfl⟩

theorem realize_residue_product : lib_op_mul__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_mul__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.spec, lib_op_mul__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.requires, lib_op_mul__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, same⟩ := hpre
  have facts := residue_facts same.1
  have other := residue_facts same.2.1
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  obtain ⟨defined, valid⟩ := reduce_realized facts.modulus
    (Specs.mulmod (specCoefficients (specRepresentative a))
      (specCoefficients (specRepresentative b)) a⟦1⟧)
  exact ⟨_, heap, a, b, _, arguments, valid_a, valid_b, rfl, valid, Frame.refl .., facts.modulus_defined,
    facts.representative_defined, other.representative_defined,
    ⟨le_rfl, by have := facts.long; lia⟩, mul_defined _ nonzero _ _, defined, rfl⟩

theorem realize_residue_multiple : lib_op_mul__i64__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_mul__i64__EuclideanRingResidueRingElem_FqPolyRingElem.spec, lib_op_mul__i64__EuclideanRingResidueRingElem_FqPolyRingElem.requires, lib_op_mul__i64__EuclideanRingResidueRingElem_FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨n, a, arguments, valid_n, valid_a, holds⟩ := hpre
  have facts := residue_facts holds
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  have first : (1 : Int) ≤ 1 ∧ (1 : Int) ≤ a.length := ⟨le_rfl, by have := facts.long; lia⟩
  obtain ⟨defined, valid⟩ := reduce_realized facts.modulus
    (specScale (n.fmod a⟦1⟧) (specCoefficients (specRepresentative a)) a⟦1⟧)
  exact ⟨_, heap, n, a, _, arguments, valid_n, valid_a, rfl, valid, Frame.refl .., facts.modulus_defined,
    first, nonzero, facts.representative_defined, scale_defined _ nonzero _ _, defined, rfl⟩

theorem realize_residue_power : lib_op_pow__EuclideanRingResidueRingElem_FqPolyRingElem__i64.Realizable := by
  intro args heap hpre
  dsimp only [lib_op_pow__EuclideanRingResidueRingElem_FqPolyRingElem__i64.spec, lib_op_pow__EuclideanRingResidueRingElem_FqPolyRingElem__i64.requires, lib_op_pow__EuclideanRingResidueRingElem_FqPolyRingElem__i64.ensures] at hpre ⊢
  obtain ⟨a, n, arguments, valid_a, valid_n, holds, _⟩ := hpre
  have facts := residue_facts holds
  obtain ⟨defined, valid⟩ := reduce_realized facts.modulus
    (Specs.powmod (specCoefficients (specRepresentative a)) n
      (specCoefficients (specModulus a)) a⟦1⟧)
  exact ⟨_, heap, a, n, _, arguments, valid_a, valid_n, rfl, valid, Frame.refl .., facts.modulus_defined,
    facts.representative_defined, facts.modulus_defined, ⟨le_rfl, by have := facts.long; lia⟩, powmod_defined _ facts.large _ _ _, defined, rfl⟩

theorem exists_list (q : Nat) [Fact q.Prime] (f : (ZMod q)[X]) : ∃ l, Canonical q l ∧ toPoly q l = f := by
  induction f using Polynomial.induction_on' with
  | add f g left right =>
    obtain ⟨c, _, rfl⟩ := left
    obtain ⟨d, _, rfl⟩ := right
    exact ⟨specAdd c d q, add_canonical q c d, toPoly_add q c d⟩
  | monomial n a =>
    refine ⟨specScale (a.val : Int) (specPow [0, 1] n q) q, scale_canonical q _ _, ?_⟩
    rw [toPoly_scale, (pow_total q [0, 1] n).2.1, toPoly_X, Int.toNat_natCast, Int.cast_natCast,
      ZMod.natCast_zmod_val, C_mul_X_pow_eq_monomial]

theorem canonical_one {q : Nat} [Fact q.Prime] {l : List Int} (canonical : Canonical q l)
    (one : toPoly q l = 1) : l = [1] := by
  have nonempty : l ≠ [] := by
    intro nil
    rw [nil, toPoly_nil] at one
    exact zero_ne_one one
  have length := canonical.natDegree nonempty
  rw [one, natDegree_one] at length
  match l, length with
  | [x], _ =>
    have value : (toPoly q [x]).coeff 0 = ((x : Int) : ZMod q) := coeff_toPoly q [x] 0
    simp only [one, coeff_one, ↓reduceIte] at value
    have bounds := canonical.reduced x (by simp)
    have large := (Fact.out : q.Prime).two_le
    have same : ((x : Int) : ZMod q) = ((1 : Int) : ZMod q) := by
      rw [Int.cast_one, value]
    rw [ZMod.intCast_eq_intCast_iff_dvd_sub] at same
    obtain ⟨k, multiple⟩ := same
    have : k = 0 := by
      by_contra nonzero
      rcases Int.lt_or_gt_of_ne nonzero with negative | positive
      · nlinarith
      · nlinarith
    subst this
    congr 1
    lia

theorem exists_inverse (q : Nat) [Fact q.Prime] {c g : List Int} (left : Canonical q c) (right : Canonical q g)
    (degree : 2 ≤ g.length) (coprime : specGcd c g q = [1]) :
    ∃ l, Canonical q (specRem l g q) ∧ specRem (specMul c (specRem l g q) q) g q = [1] := by
  have nonempty : g ≠ [] := by intro nil; rw [nil] at degree; simp at degree
  have gcd := (gcd_total q left right).1
  rw [coprime, toPoly_singleton, Int.cast_one, C_1] at gcd
  have unit : IsUnit (EuclideanDomain.gcd (toPoly q c) (toPoly q g)) :=
    isUnit_of_dvd_one (gcd.greatest _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  obtain ⟨u, v, bezout⟩ := EuclideanDomain.gcd_isUnit_iff.mp unit
  obtain ⟨l, reduced, rfl⟩ := exists_list q u
  have modulus := right.ne_zero nonempty
  have inverse := rem_canonical q right nonempty reduced.reduced
  refine ⟨l, inverse, canonical_one (rem_canonical q right nonempty (mul_canonical q _ _).reduced) ?_⟩
  have vanish (w : (ZMod q)[X]) : w * toPoly q g % toPoly q g = 0 :=
    EuclideanDomain.mod_eq_zero.mpr (dvd_mul_left _ _)
  have split := EuclideanDomain.div_add_mod (toPoly q l) (toPoly q g)
  have rewrite : toPoly q c * (toPoly q l % toPoly q g) =
      1 - (v + toPoly q c * (toPoly q l / toPoly q g)) * toPoly q g := by
    linear_combination bezout + toPoly q c * split
  rw [toPoly_rem q right nonempty, toPoly_mul, toPoly_rem q right nonempty, rewrite, sub_mod, vanish,
    sub_zero, mod_eq_self_iff modulus, degree_one]
  have := right.natDegree nonempty
  rw [degree_eq_natDegree modulus]
  exact_mod_cast (by lia : 0 < (toPoly q g).natDegree)

theorem idx_fourth (a b c d : Int) (t : List Int) : (a :: b :: c :: d :: t)⟦4⟧ = d := rfl

theorem modulus_cons (p F R : Int) (g c : List Int) :
    specModulus (p :: F :: R :: (g.length : Int) :: (g ++ c)) = p :: F :: R :: g := by
  have count : ((g.length : Int) + 4 - 5 + 1).toNat = g.length := by lia
  simp [specModulus, slice, idx_fourth]
  rw [count]
  simp

theorem representative_cons (p F R : Int) (g c : List Int) :
    specRepresentative (p :: F :: R :: (g.length : Int) :: (g ++ c)) = p :: F :: R :: c := by
  have count : ((g.length : Int) + c.length + 1 + 1 + 1 + 1 - (g.length + 5) + 1).toNat = c.length := by lia
  have skip : ((g.length : Int) + 5).toNat - 1 = g.length + 4 := by lia
  simp [specRepresentative, slice, idx_fourth]
  rw [count, skip]
  simp

theorem reduce_cons (p F R : Int) (g x : List Int) :
    specReduce (p :: F :: R :: g) x = p :: F :: R :: (g.length : Int) :: (g ++ specRem x g p) := by
  simp [specReduce, slice, coefficients_cons, idx_head]
  lia

theorem residue_shape {a : List Int} (holds : specResidue a) :
    ∃ p F R g c, a = p :: F :: R :: (g.length : Int) :: (g ++ c) := by
  match a, holds.1, holds.2.1 with
  | p :: F :: R :: n :: t, _, count =>
    have low : 2 ≤ n := count.1
    have high : n ≤ ((p :: F :: R :: n :: t).length : Int) - 4 := count.2
    simp only [List.length_cons] at high
    have length : ((t.take n.toNat).length : Int) = n := by
      rw [List.length_take]
      lia
    refine ⟨p, F, R, t.take n.toNat, t.drop n.toNat, ?_⟩
    rw [length, List.take_append_drop]

theorem canonical_of_holds {q : Nat} {c : List Int} (holds : specCanonical c q) : Canonical q c := by
  refine ⟨fun x member => ?_, ?_⟩
  · obtain ⟨i, inside, rfl⟩ := List.mem_iff_getElem.mp member
    have bounds := holds.1 ((i : Int) + 1) (mem_irange.mpr ⟨by lia, by lia⟩)
    rwa [idx_succ_getElem c inside] at bounds
  · rcases holds.2 with empty | nonzero
    · exact Or.inl (List.length_eq_zero_iff.mp empty)
    · exact Or.inr nonzero

theorem residue_cons {q : Nat} {F R : Int} {g u : List Int} (large : 2 ≤ (q : Int))
    (modulus : specResidueModulus ((q : Int) :: F :: R :: g)) (canonical : Canonical q u)
    (short : u.length < g.length) :
    specResidue ((q : Int) :: F :: R :: (g.length : Int) :: (g ++ u)) := by
  have degree : (5 : Int) ≤ ((q : Int) :: F :: R :: g).length := modulus.2.1.1
  simp only [List.length_cons] at degree
  have modulus_defined :
      Specs.modulus.ok ((q : Int) :: F :: R :: (g.length : Int) :: (g ++ u)) := by
    refine ⟨Or.inr ⟨le_rfl, ?_⟩, ⟨by decide, ?_⟩, Or.inr ⟨by decide, ?_⟩⟩ <;>
      simp only [idx_fourth, List.length_cons, List.length_append] <;> lia
  have representative_defined :
      Specs.representative.ok ((q : Int) :: F :: R :: (g.length : Int) :: (g ++ u)) := by
    refine ⟨Or.inr ⟨le_rfl, ?_⟩, ⟨by decide, ?_⟩, Or.inr ⟨?_, le_rfl⟩⟩ <;>
      simp only [idx_fourth, List.length_cons, List.length_append] <;> lia
  refine ⟨?_, ⟨?_, ?_⟩, ⟨modulus_defined, ?_⟩, ⟨representative_defined, ?_⟩,
    representative_defined, modulus_defined, ?_⟩
  · simp only [List.length_cons, List.length_append]; lia
  · simp only [idx_fourth]; lia
  · simp only [idx_fourth, List.length_cons, List.length_append]; lia
  · rw [modulus_cons]
    exact modulus
  · rw [representative_cons]
    exact prime_field_poly_cons large F R canonical
  · rw [representative_cons, modulus_cons]
    simp only [List.length_cons]
    lia

theorem realize_residue_inverse : lib_inv__EuclideanRingResidueRingElem_FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_inv__EuclideanRingResidueRingElem_FqPolyRingElem.spec, lib_inv__EuclideanRingResidueRingElem_FqPolyRingElem.requires, lib_inv__EuclideanRingResidueRingElem_FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨a, arguments, valid_a, holds, ⟨_, prime⟩, _, _, _, coprime⟩ := hpre
  have facts := residue_facts holds
  obtain ⟨p, F, R, g, c, rfl⟩ := residue_shape holds
  have modulus := facts.modulus
  have poly := holds.2.2.2.1.2
  simp only [modulus_cons, representative_cons, coefficients_cons, idx_head] at modulus poly coprime prime
  have large : 2 ≤ p := prime.1
  obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by decide) large)
  have : Fact q.Prime :=
    ⟨prime_of_trial_division (Int.ofNat_le.mp large) (fun d member => prime.2 d member)⟩
  have right : Canonical q g := by
    have holds := modulus.1.2.2
    rw [coefficients_cons, idx_head] at holds
    exact canonical_of_holds holds
  have left : Canonical q c := by
    have holds := poly.2.2
    rw [coefficients_cons, idx_head] at holds
    exact canonical_of_holds holds
  have degree : (5 : Int) ≤ ((q : Int) :: F :: R :: g).length := modulus.2.1.1
  simp only [List.length_cons] at degree
  have nonempty : g ≠ [] := by intro nil; rw [nil] at degree; simp at degree
  obtain ⟨l, inverse, product⟩ := exists_inverse q left right (by lia) coprime
  have short := rem_short q large nonempty l
  obtain ⟨_, valid⟩ := reduce_realized modulus l
  rw [reduce_cons] at valid
  have result := residue_cons large modulus inverse short
  have result_facts := residue_facts result
  have first : (1 : Int) ≤ 1 ∧ (1 : Int) ≤ ((q : Int) :: F :: R :: (g.length : Int) :: (g ++ c)).length :=
    ⟨le_rfl, by have := facts.long; lia⟩
  have nonzero : (q : Int) ≠ 0 := by lia
  refine ⟨_, heap, _, _, arguments, valid_a, rfl, valid, Frame.refl .., ?_⟩
  simp only [modulus_cons, representative_cons, coefficients_cons, idx_head]
  exact ⟨⟨result, holds, result_facts.modulus_defined, facts.modulus_defined,
      by rw [modulus_cons, modulus_cons]⟩,
    facts.representative_defined, result_facts.representative_defined,
    first, mul_defined _ nonzero _ _, facts.modulus_defined, rem_defined _ large _ _, product⟩

end Schoof
