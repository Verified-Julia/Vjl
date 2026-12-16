/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Realizable
import Mathlib.RingTheory.AdjoinRoot

open Schoof.Specs renaming coefficients → specCoefficients
open Schoof.Specs renaming polyrem → specRem
open Schoof.Specs renaming modulus → specModulus
open Schoof.Specs renaming representative → specRepresentative
open Schoof.Specs renaming reduce → specReduce
open Schoof.Specs renaming residue → specResidue
open Schoof.Specs renaming residue_modulus → specResidueModulus
open Schoof.Specs renaming addmod → specAdd
open Schoof.Specs renaming submod → specSub
open Schoof.Specs renaming scalemod → specScale
open Schoof.Specs renaming mulmod → specMul
open Schoof.Specs renaming polygcd → specGcd
open Schoof.Specs renaming canonical → specCanonical
open Schoof.Specs renaming monic → specMonic
open Schoof.Specs renaming residue_sum → residueSum
open Schoof.Specs renaming residue_difference → residueDifference
open Schoof.Specs renaming residue_product → residueProduct
open Schoof.Specs renaming residue_multiple → residueMultiple
open Schoof.Specs renaming residue_negation → residueNegation
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial
namespace Schoof

theorem cast_injective {q : Nat} {x y : Int} (low : 0 ≤ x ∧ x < q) (high : 0 ≤ y ∧ y < q)
    (same : (x : ZMod q) = (y : ZMod q)) : x = y := by
  have congruent := (ZMod.intCast_eq_intCast_iff x y q).mp same
  unfold Int.ModEq at congruent
  rwa [Int.emod_eq_of_lt low.1 low.2, Int.emod_eq_of_lt high.1 high.2] at congruent

theorem canonical_zero {q : Nat} {c : List Int} (canonical : Canonical q c) (zero : toPoly q c = 0) : c = [] := by
  by_contra nonempty
  exact canonical.ne_zero nonempty zero

theorem canonical_ext {q : Nat} {c d : List Int} (left : Canonical q c) (right : Canonical q d)
    (same : toPoly q c = toPoly q d) : c = d := by
  by_cases empty : c = []
  · subst empty
    rw [toPoly_nil] at same
    exact (canonical_zero right same.symm).symm
  · have other : d ≠ [] := by
      intro nil
      subst nil
      rw [toPoly_nil] at same
      exact empty (canonical_zero left same)
    have length : c.length = d.length := by
      have := left.natDegree empty
      have := right.natDegree other
      rw [same] at *
      lia
    refine List.ext_getElem length fun i inside inside' => ?_
    have value := congrArg (fun f => f.coeff i) same
    simp only [coeff_toPoly, idx_succ_getElem c inside, idx_succ_getElem d inside'] at value
    exact cast_injective (left.reduced _ (List.getElem_mem _)) (right.reduced _ (List.getElem_mem _)) value

structure Modulus (q : Nat) (F R : Int) (g : List Int) : Prop where
  holds : specResidueModulus ((q : Int) :: F :: R :: g)

theorem Modulus.large {q : Nat} {F R : Int} {g : List Int} (modulus : Modulus q F R g) : (2 : Int) ≤ q :=
  modulus.holds.1.2.1

theorem Modulus.canonical {q : Nat} {F R : Int} {g : List Int} (modulus : Modulus q F R g) : Canonical q g := by
  have holds := modulus.holds.1.2.2
  rw [coefficients_cons, idx_head] at holds
  exact canonical_of_holds holds

theorem Modulus.long {q : Nat} {F R : Int} {g : List Int} (modulus : Modulus q F R g) : 2 ≤ g.length := by
  have degree : (5 : Int) ≤ ((q : Int) :: F :: R :: g).length := modulus.holds.2.1.1
  simp only [List.length_cons] at degree
  lia

theorem Modulus.nonempty {q : Nat} {F R : Int} {g : List Int} (modulus : Modulus q F R g) : g ≠ [] := by
  intro nil
  have := modulus.long
  rw [nil] at this
  simp at this

def Member (q : Nat) (F R : Int) (g a : List Int) : Prop :=
  ∃ c, Canonical q c ∧ c.length < g.length ∧ a = (q : Int) :: F :: R :: (g.length : Int) :: (g ++ c)

noncomputable def cls (q : Nat) (g a : List Int) : AdjoinRoot (toPoly q g) :=
  AdjoinRoot.mk (toPoly q g) (toPoly q (specCoefficients (specRepresentative a)))

theorem cls_cons (q : Nat) (F R : Int) (g c : List Int) :
    cls q g ((q : Int) :: F :: R :: (g.length : Int) :: (g ++ c)) = AdjoinRoot.mk (toPoly q g) (toPoly q c) := by
  rw [cls, representative_cons, coefficients_cons]

variable {q : Nat} [Fact q.Prime] {F R : Int} {g : List Int}

omit [Fact q.Prime] in
theorem Member.residue (modulus : Modulus q F R g) {a : List Int} (member : Member q F R g a) :
    specResidue a ∧ specModulus a = (q : Int) :: F :: R :: g := by
  obtain ⟨c, canonical, short, rfl⟩ := member
  exact ⟨residue_cons modulus.large modulus.holds canonical short, modulus_cons _ _ _ _ _⟩

omit [Fact q.Prime] in
theorem Member.facts (modulus : Modulus q F R g) {a : List Int} (member : Member q F R g a) : ResidueFacts a :=
  residue_facts (member.residue modulus).1

omit [Fact q.Prime] in
theorem Member.head {a : List Int} (member : Member q F R g a) : a⟦1⟧ = q := by
  obtain ⟨c, _, _, rfl⟩ := member
  rfl

theorem reduce_member (modulus : Modulus q F R g) {x : List Int} (reduced : ∀ y ∈ x, 0 ≤ y ∧ y < q) :
    Member q F R g (specReduce ((q : Int) :: F :: R :: g) x) ∧
      cls q g (specReduce ((q : Int) :: F :: R :: g) x) = AdjoinRoot.mk (toPoly q g) (toPoly q x) := by
  rw [reduce_cons]
  refine ⟨⟨specRem x g q, rem_canonical q modulus.canonical modulus.nonempty reduced,
    rem_short q modulus.large modulus.nonempty x, rfl⟩, ?_⟩
  rw [cls_cons, toPoly_rem q modulus.canonical modulus.nonempty, AdjoinRoot.mk_eq_mk]
  have split := EuclideanDomain.div_add_mod (toPoly q x) (toPoly q g)
  exact ⟨-(toPoly q x / toPoly q g), by linear_combination split⟩

theorem cls_injective (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) (same : cls q g a = cls q g b) : a = b := by
  obtain ⟨c, canonical, short, rfl⟩ := left
  obtain ⟨d, canonical', short', rfl⟩ := right
  rw [cls_cons, cls_cons, AdjoinRoot.mk_eq_mk] at same
  have nonzero := modulus.canonical.ne_zero modulus.nonempty
  have degree := modulus.canonical.natDegree modulus.nonempty
  have small : (toPoly q c - toPoly q d).degree < (toPoly q g).degree := by
    refine lt_of_le_of_lt (degree_sub_le _ _) (max_lt ?_ ?_)
    · refine lt_of_lt_of_le (degree_toPoly_lt q c) ?_
      rw [degree_eq_natDegree nonzero]
      exact_mod_cast (by lia : c.length ≤ (toPoly q g).natDegree)
    · refine lt_of_lt_of_le (degree_toPoly_lt q d) ?_
      rw [degree_eq_natDegree nonzero]
      exact_mod_cast (by lia : d.length ≤ (toPoly q g).natDegree)
  have equal := sub_eq_zero.mp (eq_zero_of_dvd_of_degree_lt same small)
  rw [canonical_ext canonical canonical' equal]

theorem sum_member (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) :
    Member q F R g (residueSum a b) ∧ cls q g (residueSum a b) = cls q g a + cls q g b := by
  obtain ⟨c, _, _, rfl⟩ := left
  obtain ⟨d, _, _, rfl⟩ := right
  simp only [residueSum, modulus_cons, representative_cons, coefficients_cons, idx_head, cls_cons]
  obtain ⟨member, value⟩ := reduce_member modulus (add_canonical q c d).reduced
  exact ⟨member, by rw [value, toPoly_add, map_add]⟩

omit [Fact q.Prime] in
theorem sum_defined (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) : Specs.residue_sum.ok a b := by
  have facts := left.facts modulus
  have other := right.facts modulus
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  exact ⟨facts.modulus_defined, facts.representative_defined, other.representative_defined, ⟨le_rfl, by have := facts.long; lia⟩,
    add_defined _ nonzero _ _, (reduce_realized facts.modulus _).1⟩

theorem difference_member (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) :
    Member q F R g (residueDifference a b) ∧ cls q g (residueDifference a b) = cls q g a - cls q g b := by
  obtain ⟨c, _, _, rfl⟩ := left
  obtain ⟨d, _, _, rfl⟩ := right
  simp only [residueDifference, modulus_cons, representative_cons, coefficients_cons, idx_head, cls_cons]
  obtain ⟨member, value⟩ := reduce_member modulus (sub_canonical q c d).reduced
  exact ⟨member, by rw [value, toPoly_sub, map_sub]⟩

omit [Fact q.Prime] in
theorem difference_defined (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) : Specs.residue_difference.ok a b := by
  have facts := left.facts modulus
  have other := right.facts modulus
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  exact ⟨facts.modulus_defined, facts.representative_defined, other.representative_defined, ⟨le_rfl, by have := facts.long; lia⟩,
    sub_defined _ nonzero _ _, (reduce_realized facts.modulus _).1⟩

theorem product_member (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) :
    Member q F R g (residueProduct a b) ∧ cls q g (residueProduct a b) = cls q g a * cls q g b := by
  obtain ⟨c, _, _, rfl⟩ := left
  obtain ⟨d, _, _, rfl⟩ := right
  simp only [residueProduct, modulus_cons, representative_cons, coefficients_cons, idx_head, cls_cons]
  obtain ⟨member, value⟩ := reduce_member modulus (mul_canonical q c d).reduced
  exact ⟨member, by rw [value, toPoly_mul, map_mul]⟩

omit [Fact q.Prime] in
theorem product_defined (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) : Specs.residue_product.ok a b := by
  have facts := left.facts modulus
  have other := right.facts modulus
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  exact ⟨facts.modulus_defined, facts.representative_defined, other.representative_defined, ⟨le_rfl, by have := facts.long; lia⟩,
    mul_defined _ nonzero _ _, (reduce_realized facts.modulus _).1⟩

theorem multiple_member (modulus : Modulus q F R g) (n : Int) {a : List Int} (member : Member q F R g a) :
    Member q F R g (residueMultiple n a) ∧
      cls q g (residueMultiple n a) = (n : AdjoinRoot (toPoly q g)) * cls q g a := by
  obtain ⟨c, _, _, rfl⟩ := member
  simp only [residueMultiple, modulus_cons, representative_cons, coefficients_cons, idx_head, cls_cons]
  obtain ⟨member, value⟩ := reduce_member modulus (scale_canonical q (n.fmod q) c).reduced
  refine ⟨member, ?_⟩
  rw [value, toPoly_scale, cast_fmod, map_mul, AdjoinRoot.mk_C, map_intCast]

omit [Fact q.Prime] in
theorem multiple_defined (modulus : Modulus q F R g) (n : Int) {a : List Int} (member : Member q F R g a) :
    Specs.residue_multiple.ok n a := by
  have facts := member.facts modulus
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  have first : (1 : Int) ≤ 1 ∧ (1 : Int) ≤ a.length := ⟨le_rfl, by have := facts.long; lia⟩
  exact ⟨facts.modulus_defined, first, nonzero, facts.representative_defined,
    scale_defined _ nonzero _ _, (reduce_realized facts.modulus _).1⟩

theorem negation_member (modulus : Modulus q F R g) {a : List Int} (member : Member q F R g a) :
    Member q F R g (residueNegation a) ∧ cls q g (residueNegation a) = -cls q g a := by
  obtain ⟨c, _, _, rfl⟩ := member
  simp only [residueNegation, modulus_cons, representative_cons, coefficients_cons, idx_head, cls_cons]
  obtain ⟨member, value⟩ := reduce_member modulus (sub_canonical q [] c).reduced
  refine ⟨member, ?_⟩
  rw [value, toPoly_sub, toPoly_nil, zero_sub, map_neg]

omit [Fact q.Prime] in
theorem negation_defined (modulus : Modulus q F R g) {a : List Int} (member : Member q F R g a) :
    Specs.residue_negation.ok a := by
  have facts := member.facts modulus
  have nonzero : a⟦1⟧ ≠ 0 := by have := facts.large; lia
  exact ⟨facts.modulus_defined, facts.representative_defined, ⟨le_rfl, by have := facts.long; lia⟩, sub_defined _ nonzero _ _, (reduce_realized facts.modulus _).1⟩

omit [Fact q.Prime] in
theorem member_of_coordinate (modulus : Modulus q F R g) {a : List Int}
    (holds : Specs.coordinate ((q : Int) :: F :: R :: g) a) : Member q F R g a := by
  obtain ⟨residue, _, same⟩ := holds
  obtain ⟨p, F', R', g', c, rfl⟩ := residue_shape residue
  rw [modulus_cons] at same
  obtain ⟨rfl, rfl, rfl, rfl⟩ : p = q ∧ F' = F ∧ R' = R ∧ g' = g := by
    simp only [List.cons.injEq] at same
    exact ⟨same.1, same.2.1, same.2.2.1, same.2.2.2⟩
  have poly := residue.2.2.2.1.2
  have short := residue.2.2.2.2.2.2
  rw [representative_cons] at poly
  rw [representative_cons, modulus_cons] at short
  simp only [List.length_cons] at short
  have canonical := poly.2.2
  rw [coefficients_cons, idx_head] at canonical
  exact ⟨c, canonical_of_holds canonical, by lia, rfl⟩

omit [Fact q.Prime] in
theorem coordinate_of_member (modulus : Modulus q F R g) {a : List Int} (member : Member q F R g a) :
    Specs.coordinate ((q : Int) :: F :: R :: g) a :=
  ⟨(member.residue modulus).1, (member.facts modulus).modulus_defined, (member.residue modulus).2⟩

theorem monic_last {c : List Int} (canonical : Canonical q c) (nonempty : c ≠ []) :
    (specMonic c q)⟦((specMonic c q).length : Int)⟧ = 1 := by
  obtain ⟨poly, length⟩ := toPoly_monic q canonical nonempty
  have positive := List.length_pos_iff.mpr nonempty
  have result := monic_canonical q canonical
  have top := coeff_toPoly q (specMonic c q) (c.length - 1)
  rw [poly, coeff_C_mul, coeff_toPoly, show ((c.length - 1 : Nat) : Int) + 1 = c.length by lia,
    inv_mul_cancel₀ (canonical.leading nonempty)] at top
  rw [length]
  refine cast_injective (result.reduced _ (idx_mem (by lia) (by lia))) ⟨by decide, ?_⟩ ?_
  · have := (Fact.out : q.Prime).two_le
    lia
  · rw [← top, Int.cast_one]

theorem gcd_monic {c d : List Int} (left : Canonical q c) (right : Canonical q d) :
    specGcd c d q = [] ∨ (specGcd c d q)⟦((specGcd c d q).length : Int)⟧ = 1 := by
  have large : (2 : Int) ≤ q := by have := (Fact.out : q.Prime).two_le; lia
  have value := Specs.polygcd.eq_def c d q
  by_cases stop : d.length = 0
  · simp only [stop, ↓reduceIte] at value
    rw [value]
    by_cases empty : c = []
    · subst empty
      left
      rw [specMonic]
      simp
    · exact Or.inr (monic_last left empty)
  · have nonempty : d ≠ [] := fun nil => stop (by simp [nil])
    have short := rem_short q large nonempty c
    have guard : Specs.polyrem.ok c d q ∧ ((specRem c d q).length : Int) < d.length :=
      ⟨rem_defined q large c d, by lia⟩
    simp only [stop, ↓reduceIte] at value
    rw [choose_then guard] at value
    rw [value]
    exact gcd_monic right (rem_canonical q right nonempty left.reduced)
termination_by d.length
decreasing_by exact short

theorem gcd_one {c d : List Int} (left : Canonical q c) (right : Canonical q d)
    (length : (specGcd c d q).length = 1) : specGcd c d q = [1] := by
  rcases gcd_monic left right with empty | monic
  · rw [empty] at length
    simp at length
  · rw [length] at monic
    match h : specGcd c d q, length with
    | [x], _ =>
      rw [h] at monic
      have : x = 1 := monic
      rw [this]

theorem unit_of_gcd (modulus : Modulus q F R g) {c : List Int} (canonical : Canonical q c)
    (coprime : specGcd c g q = [1]) : IsUnit (AdjoinRoot.mk (toPoly q g) (toPoly q c)) := by
  have gcd := (gcd_total q canonical modulus.canonical).1
  rw [coprime, toPoly_singleton, Int.cast_one, C_1] at gcd
  have unit : IsUnit (EuclideanDomain.gcd (toPoly q c) (toPoly q g)) :=
    isUnit_of_dvd_one (gcd.greatest _ (EuclideanDomain.gcd_dvd_left _ _) (EuclideanDomain.gcd_dvd_right _ _))
  obtain ⟨u, v, bezout⟩ := EuclideanDomain.gcd_isUnit_iff.mp unit
  have image := congrArg (AdjoinRoot.mk (toPoly q g)) bezout
  rw [map_add, map_mul, map_mul, AdjoinRoot.mk_self, mul_zero, add_zero, map_one] at image
  exact IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact image)

theorem gcd_nonempty (modulus : Modulus q F R g) {c : List Int} (canonical : Canonical q c) :
    specGcd c g q ≠ [] := by
  intro nil
  have gcd := (gcd_total q canonical modulus.canonical).1
  rw [nil, toPoly_nil] at gcd
  exact modulus.canonical.ne_zero modulus.nonempty (zero_dvd_iff.mp gcd.right)

theorem zero_of_gcd_full (modulus : Modulus q F R g) {c : List Int} (canonical : Canonical q c)
    (short : c.length < g.length) (full : g.length ≤ (specGcd c g q).length) : c = [] := by
  by_contra nonempty
  have gcd := (gcd_total q canonical modulus.canonical).1
  have common := gcd_canonical q canonical modulus.canonical
  have degree := common.natDegree (gcd_nonempty modulus canonical)
  have bound := natDegree_le_of_dvd gcd.left (canonical.ne_zero nonempty)
  have := canonical.natDegree nonempty
  lia

theorem factor_of_gcd (modulus : Modulus q F R g) {c : List Int} (canonical : Canonical q c)
    (nontrivial : (specGcd c g q).length ≠ 1) (proper : (specGcd c g q).length < g.length) :
    Specs.proper_factor ((q : Int) :: F :: R :: g) ((q : Int) :: F :: R :: specGcd c g q) := by
  have large := modulus.large
  have common := gcd_canonical q canonical modulus.canonical
  have nonempty := gcd_nonempty modulus canonical
  have positive := List.length_pos_iff.mpr nonempty
  have gcd := (gcd_total q canonical modulus.canonical).1
  have bound : (((q : Int) :: F :: R :: g).length : Int) ≤ IntTy.i64.max.tdiv 2 := modulus.holds.2.1.2
  simp only [List.length_cons] at bound
  have last : (specGcd c g q)⟦((specGcd c g q).length : Int)⟧ = 1 :=
    (gcd_monic canonical modulus.canonical).resolve_left nonempty
  have remainder : specRem g (specGcd c g q) q = [] := by
    refine canonical_zero (rem_canonical q common nonempty modulus.canonical.reduced) ?_
    rw [toPoly_rem q common nonempty]
    exact EuclideanDomain.mod_eq_zero.mpr gcd.right
  have poly := prime_field_poly_cons large F R common
  refine ⟨⟨poly, ⟨?_, ?_⟩, ?_⟩, same_ring_cons large F R modulus.canonical common, ?_,
    ?_, ?_⟩
  · simp only [List.length_cons]; lia
  · simp only [List.length_cons]; lia
  · rw [show (((q : Int) :: F :: R :: specGcd c g q).length : Int) = ((specGcd c g q).length : Int) + 3 by
      simp only [List.length_cons]; lia]
    rw [show ((q : Int) :: F :: R :: specGcd c g q)⟦((specGcd c g q).length : Int) + 3⟧ =
      (specGcd c g q)⟦((specGcd c g q).length : Int)⟧ by
        unfold idx
        rw [show ((specGcd c g q).length : Int) + 3 - 1 = (((specGcd c g q).length - 1 + 3 : Nat) : Int) by lia,
          show ((specGcd c g q).length : Int) - 1 = (((specGcd c g q).length - 1 : Nat) : Int) by lia]
        rfl]
    exact last
  · simp only [List.length_cons]; lia
  · rw [coefficients_cons, coefficients_cons, idx_head]
    exact rem_defined _ large _ _
  · rw [coefficients_cons, coefficients_cons, idx_head]
    exact remainder

section Curve

variable {K : Type*} [CommRing K]

theorem chord_closure {a b c x u z v s i : K} (left : c * u ^ 2 = x ^ 3 + a * x + b)
    (right : c * v ^ 2 = z ^ 3 + a * z + b) (inverse : (z - x) * i = 1) (slope : s * (z - x) = v - u) :
    c * (s * (x - (c * s ^ 2 - x - z)) - u) ^ 2 =
      (c * s ^ 2 - x - z) ^ 3 + a * (c * s ^ 2 - x - z) + b := by
  linear_combination (1 - i * (c * s ^ 2 - x - z - x)) * left + i * (c * s ^ 2 - x - z - x) * right +
    i * (c * s ^ 2 - x - z - x) * c * (v + s * (z - x) + u) * slope +
    (c * s ^ 2 - x - z - x) * (a + 2 * c * s ^ 2 * x - 2 * c * s * u -
      (x * z + x * (c * s ^ 2 - x - z) + z * (c * s ^ 2 - x - z))) * inverse

theorem tangent_closure {a b c x u s : K} (left : c * u ^ 2 = x ^ 3 + a * x + b)
    (slope : s * (2 * c * u) = 3 * x ^ 2 + a) :
    c * (s * (x - (c * s ^ 2 - x - x)) - u) ^ 2 =
      (c * s ^ 2 - x - x) ^ 3 + a * (c * s ^ 2 - x - x) + b := by
  linear_combination left + (c * s ^ 2 - x - x - x) * slope

theorem opposite_ordinates {a b c x u v : K} (left : c * u ^ 2 = x ^ 3 + a * x + b)
    (right : c * v ^ 2 = x ^ 3 + a * x + b) (curve : IsUnit c) (difference : IsUnit (u - v)) : u = -v := by
  have product : c * (u - v) * (u + v) = 0 := by linear_combination left - right
  exact eq_neg_of_add_eq_zero_left ((curve.mul difference).mul_right_eq_zero.mp product)

theorem zero_ordinate {c u : K} (two : IsUnit (2 : K)) (curve : IsUnit c) (zero : 2 * c * u = 0) : u = 0 :=
  (two.mul curve).mul_right_eq_zero.mp zero

theorem tangent_point {a b c x u i : K} (left : c * u ^ 2 = x ^ 3 + a * x + b) (inverse : 2 * c * u * i = 1) :
    c * ((3 * (x * x) + a) * i * (x - (c * ((3 * (x * x) + a) * i) ^ 2 - x - x)) - u) ^ 2 =
      (c * ((3 * (x * x) + a) * i) ^ 2 - x - x) ^ 3 + a * (c * ((3 * (x * x) + a) * i) ^ 2 - x - x) + b :=
  tangent_closure left (by linear_combination (3 * (x * x) + a) * inverse)

theorem tangent_abscissa (a x : K) {c u i : K} (inverse : 2 * c * u * i = 1) :
    (2 * c * u) ^ 2 * (c * ((3 * (x * x) + a) * i) ^ 2 - x - x + x + x) = c * (3 * (x * x) + a) ^ 2 := by
  linear_combination c * (3 * (x * x) + a) ^ 2 * (2 * c * u * i + 1) * inverse

theorem tangent_ordinate (a x : K) {c u i : K} (inverse : 2 * c * u * i = 1) :
    2 * c * u * ((3 * (x * x) + a) * i * (x - (c * ((3 * (x * x) + a) * i) ^ 2 - x - x)) - u + u) =
      (3 * (x * x) + a) * (x - (c * ((3 * (x * x) + a) * i) ^ 2 - x - x)) := by
  linear_combination (3 * (x * x) + a) * (x - (c * ((3 * (x * x) + a) * i) ^ 2 - x - x)) * inverse

theorem chord_point {a b c x u z v i : K} (left : c * u ^ 2 = x ^ 3 + a * x + b)
    (right : c * v ^ 2 = z ^ 3 + a * z + b) (inverse : (z - x) * i = 1) :
    c * ((v - u) * i * (x - (c * ((v - u) * i) ^ 2 - x - z)) - u) ^ 2 =
      (c * ((v - u) * i) ^ 2 - x - z) ^ 3 + a * (c * ((v - u) * i) ^ 2 - x - z) + b :=
  chord_closure left right inverse (by linear_combination (v - u) * inverse)

theorem chord_abscissa (c u v : K) {x z i : K} (inverse : (z - x) * i = 1) :
    (z - x) ^ 2 * (c * ((v - u) * i) ^ 2 - x - z + x + z) = c * (v - u) ^ 2 := by
  linear_combination c * (v - u) ^ 2 * ((z - x) * i + 1) * inverse

theorem chord_ordinate (c u v : K) {x z i : K} (inverse : (z - x) * i = 1) :
    (z - x) * ((v - u) * i * (x - (c * ((v - u) * i) ^ 2 - x - z)) - u + u) =
      (v - u) * (x - (c * ((v - u) * i) ^ 2 - x - z)) := by
  linear_combination (v - u) * (x - (c * ((v - u) * i) ^ 2 - x - z)) * inverse

end Curve

theorem two_unit (odd : q ≠ 2) : IsUnit (2 : AdjoinRoot (toPoly q g)) := by
  have nonzero : (2 : ZMod q) ≠ 0 := by
    intro zero
    have divides := (ZMod.natCast_eq_zero_iff 2 q).mp (by exact_mod_cast zero)
    have := Nat.le_of_dvd (by decide) divides
    have := (Fact.out : q.Prime).two_le
    lia
  have image := (IsUnit.mk0 _ nonzero).map (AdjoinRoot.of (toPoly q g))
  rwa [map_ofNat] at image

omit [Fact q.Prime] in
theorem member_of_same_ring (modulus : Modulus q F R g) {a d : List Int} (member : Member q F R g d)
    (same : Specs.same_residue_ring a d) : Member q F R g a :=
  member_of_coordinate modulus ⟨same.1, same.2.2.1, same.2.2.2.2.trans (member.residue modulus).2⟩

theorem inverse_class (modulus : Modulus q F R g) {c e : List Int}
    (product : specRem (specMul c e q) g q = [1]) :
    AdjoinRoot.mk (toPoly q g) (toPoly q c) * AdjoinRoot.mk (toPoly q g) (toPoly q e) = 1 := by
  have value := congrArg (toPoly q) product
  rw [toPoly_rem q modulus.canonical modulus.nonempty, toPoly_mul, toPoly_singleton, Int.cast_one, C_1] at value
  rw [← map_mul, ← map_one (AdjoinRoot.mk (toPoly q g)), AdjoinRoot.mk_eq_mk]
  have split := EuclideanDomain.div_add_mod (toPoly q c * toPoly q e) (toPoly q g)
  exact ⟨toPoly q c * toPoly q e / toPoly q g, by linear_combination -split + value⟩

theorem algebra_shape {h a b cubic : List Int}
    (holds : Specs.curve_algebra h a b cubic) :
    ∃ (q : Nat) (F R : Int) (g : List Int), Fact q.Prime ∧ h = (q : Int) :: F :: R :: g ∧ Modulus q F R g ∧
      q ≠ 2 ∧ Member q F R g a ∧ Member q F R g b ∧ Member q F R g cubic ∧ IsUnit (cls q g cubic) := by
  obtain ⟨modulus, ⟨_, prime⟩, odd, first, second, third, unit⟩ := holds
  match h, modulus.1.1 with
  | p :: F :: R :: g, _ =>
    rw [idx_head] at prime odd
    have large : 2 ≤ p := prime.1
    obtain ⟨q, rfl⟩ := Int.eq_ofNat_of_zero_le (le_trans (by decide) large)
    have fact : Fact q.Prime :=
      ⟨prime_of_trial_division (Int.ofNat_le.mp large) (fun d member => prime.2 d member)⟩
    have modulus : Modulus q F R g := ⟨modulus⟩
    have member := member_of_coordinate modulus third
    refine ⟨q, F, R, g, fact, rfl, modulus, fun two => odd (by rw [two]; rfl), member_of_coordinate modulus first,
      member_of_coordinate modulus second, member, ?_⟩
    obtain ⟨c, canonical, _, rfl⟩ := member
    have coprime := unit.2.2.2.2
    rw [representative_cons, modulus_cons, coefficients_cons, coefficients_cons, idx_head] at coprime
    rw [cls_cons]
    exact unit_of_gcd modulus canonical coprime

theorem sum_fold (a b : List Int) :
    specReduce (specModulus a) (specAdd (specCoefficients (specRepresentative a))
      (specCoefficients (specRepresentative b)) a⟦1⟧) = residueSum a b := rfl

theorem difference_fold (a b : List Int) :
    specReduce (specModulus a) (specSub (specCoefficients (specRepresentative a))
      (specCoefficients (specRepresentative b)) a⟦1⟧) = residueDifference a b := rfl

theorem product_fold (a b : List Int) :
    specReduce (specModulus a) (specMul (specCoefficients (specRepresentative a))
      (specCoefficients (specRepresentative b)) a⟦1⟧) = residueProduct a b := rfl

theorem multiple_fold (n : Int) (a : List Int) :
    specReduce (specModulus a) (specScale (n.fmod a⟦1⟧) (specCoefficients (specRepresentative a)) a⟦1⟧) =
      residueMultiple n a := rfl

theorem negation_fold (a : List Int) :
    specReduce (specModulus a) (specSub [] (specCoefficients (specRepresentative a)) a⟦1⟧) =
      residueNegation a := rfl

theorem cls_sum (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a) (right : Member q F R g b) :
    cls q g (residueSum a b) = cls q g a + cls q g b :=
  (sum_member modulus left right).2

theorem cls_difference (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) : cls q g (residueDifference a b) = cls q g a - cls q g b :=
  (difference_member modulus left right).2

theorem cls_product (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) : cls q g (residueProduct a b) = cls q g a * cls q g b :=
  (product_member modulus left right).2

theorem cls_multiple (modulus : Modulus q F R g) (n : Int) {a : List Int} (member : Member q F R g a) :
    cls q g (residueMultiple n a) = (n : AdjoinRoot (toPoly q g)) * cls q g a :=
  (multiple_member modulus n member).2

theorem cls_negation (modulus : Modulus q F R g) {a : List Int} (member : Member q F R g a) :
    cls q g (residueNegation a) = -cls q g a :=
  (negation_member modulus member).2

set_option hygiene false in
macro "members" : tactic => `(tactic| repeat' (first
  | with_reducible assumption
  | with_reducible exact (to_true (by assumption)).1
  | with_reducible refine (sum_member ‹Modulus _ _ _ _› ?_ ?_).1
  | with_reducible refine (difference_member ‹Modulus _ _ _ _› ?_ ?_).1
  | with_reducible refine (product_member ‹Modulus _ _ _ _› ?_ ?_).1
  | with_reducible refine (multiple_member ‹Modulus _ _ _ _› _ ?_).1
  | with_reducible refine (negation_member ‹Modulus _ _ _ _› ?_).1))

macro "classes" place:(Lean.Parser.Tactic.location)? : tactic => `(tactic|
  simp (disch := members) only [cls_sum ‹Modulus _ _ _ _›, cls_difference ‹Modulus _ _ _ _›,
    cls_product ‹Modulus _ _ _ _›, cls_multiple ‹Modulus _ _ _ _›, cls_negation ‹Modulus _ _ _ _›,
    Int.cast_ofNat] $[$place]?)

omit [Fact q.Prime] in
theorem same_of_members (modulus : Modulus q F R g) {a b : List Int} (left : Member q F R g a)
    (right : Member q F R g b) : Specs.same_residue_ring a b :=
  ⟨(left.residue modulus).1, (right.residue modulus).1, (left.facts modulus).modulus_defined,
    (right.facts modulus).modulus_defined, by rw [(left.residue modulus).2, (right.residue modulus).2]⟩

omit [Fact q.Prime] in
theorem residue_of_member (modulus : Modulus q F R g) {a : List Int} (member : Member q F R g a) :
    specResidue a :=
  (member.residue modulus).1

omit [Fact q.Prime] in
theorem nonzero_of_class {a : List Int} (member : Member q F R g a) (nonzero : cls q g a ≠ 0) :
    specCoefficients (specRepresentative a) ≠ [] := by
  obtain ⟨c, _, _, rfl⟩ := member
  rw [representative_cons, coefficients_cons]
  intro nil
  subst nil
  exact nonzero (by rw [cls_cons, toPoly_nil, map_zero])

theorem gcd_of_unit (modulus : Modulus q F R g) {c : List Int} (canonical : Canonical q c)
    (unit : IsUnit (AdjoinRoot.mk (toPoly q g) (toPoly q c))) : specGcd c g q = [1] := by
  obtain ⟨gcd, shape⟩ := gcd_total q canonical modulus.canonical
  obtain ⟨e, inverse⟩ := unit.exists_right_inv
  obtain ⟨e, rfl⟩ := AdjoinRoot.mk_surjective e
  rw [← map_mul, ← map_one (AdjoinRoot.mk (toPoly q g)), AdjoinRoot.mk_eq_mk] at inverse
  have one : toPoly q (specGcd c g q) ∣ 1 := by
    have difference := dvd_sub (dvd_mul_of_dvd_left gcd.left e) (gcd.right.trans inverse)
    simpa using difference
  have degree := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one one)
  refine gcd_one canonical modulus.canonical ?_
  rcases shape with empty | count
  · exact absurd empty (gcd_nonempty modulus canonical)
  · lia

theorem unit_holds (modulus : Modulus q F R g) {a : List Int} (member : Member q F R g a)
    (unit : IsUnit (cls q g a)) : Specs.residue_unit a := by
  have facts := member.facts modulus
  have large := modulus.large
  obtain ⟨c, canonical, _, rfl⟩ := member
  rw [cls_cons] at unit
  refine ⟨facts.representative_defined, facts.modulus_defined, ⟨le_rfl, by have := facts.long; lia⟩, ?_, ?_⟩
  · rw [idx_head]
    exact gcd_defined _ large _ _
  · rw [representative_cons, modulus_cons, coefficients_cons, coefficients_cons, idx_head]
    exact gcd_of_unit modulus canonical unit

macro "spec_split" : tactic => `(tactic| repeat' (first
  | with_reducible exact sum_defined ‹Modulus _ _ _ _› (by members) (by members)
  | with_reducible exact difference_defined ‹Modulus _ _ _ _› (by members) (by members)
  | with_reducible exact product_defined ‹Modulus _ _ _ _› (by members) (by members)
  | with_reducible exact multiple_defined ‹Modulus _ _ _ _› _ (by members)
  | with_reducible exact negation_defined ‹Modulus _ _ _ _› (by members)
  | with_reducible refine unit_holds ‹Modulus _ _ _ _› (by members) ?_
  | with_reducible refine cls_injective ‹Modulus _ _ _ _› (by members) (by members) ?_
  | with_reducible refine And.intro ?_ ?_))

section Points

variable {a b c x u z v w t : List Int}

theorem on_curve_iff (modulus : Modulus q F R g) (member_a : Member q F R g a) (member_b : Member q F R g b)
    (member_c : Member q F R g c) (member_x : Member q F R g x) (member_u : Member q F R g u) :
    Specs.on_curve a b c x u ↔
      cls q g c * (cls q g u * cls q g u) =
        cls q g x * (cls q g x * cls q g x) + cls q g a * cls q g x + cls q g b := by
  constructor
  · intro holds
    have equal := congrArg (cls q g) holds.2.2.2.2.2.2.2
    classes at equal
    exact equal
  · intro equal
    spec_split
    classes
    exact equal

theorem point_equation (modulus : Modulus q F R g) (member_a : Member q F R g a) (member_b : Member q F R g b)
    (member_c : Member q F R g c)
    (holds : Specs.curve_point
      ((q : Int) :: F :: R :: g) a b c true x u) :
    cls q g c * cls q g u ^ 2 = cls q g x ^ 3 + cls q g a * cls q g x + cls q g b := by
  have equation := (on_curve_iff modulus member_a member_b member_c (member_of_coordinate modulus holds.1)
    (member_of_coordinate modulus holds.2.1)).mp (holds.2.2.resolve_left (fun wrong => wrong rfl))
  linear_combination equation

theorem point_of (modulus : Modulus q F R g) (member_a : Member q F R g a) (member_b : Member q F R g b)
    (member_c : Member q F R g c) (member_x : Member q F R g x) (member_u : Member q F R g u) (finite : Bool)
    (curve : finite = true →
      cls q g c * cls q g u ^ 2 = cls q g x ^ 3 + cls q g a * cls q g x + cls q g b) :
    Specs.curve_point
      ((q : Int) :: F :: R :: g) a b c finite x u := by
  refine ⟨coordinate_of_member modulus member_x, coordinate_of_member modulus member_u, ?_⟩
  by_cases flag : finite = true
  · exact Or.inr ((on_curve_iff modulus member_a member_b member_c member_x member_u).mpr
      (by linear_combination curve flag))
  · exact Or.inl flag

theorem eq_negation (modulus : Modulus q F R g) (member_u : Member q F R g u) (member_v : Member q F R g v) :
    u = residueNegation v ↔ cls q g u = -cls q g v := by
  constructor
  · intro equal
    rw [equal, cls_negation modulus member_v]
  · intro equal
    exact cls_injective modulus member_u (negation_member modulus member_v).1
      (by rw [cls_negation modulus member_v, equal])

theorem chord_of (modulus : Modulus q F R g) (member_c : Member q F R g c) (member_x : Member q F R g x)
    (member_u : Member q F R g u) (member_z : Member q F R g z) (member_v : Member q F R g v)
    (member_w : Member q F R g w) (member_t : Member q F R g t) (unit : IsUnit (cls q g z - cls q g x))
    (abscissa : (cls q g z - cls q g x) ^ 2 * (cls q g w + cls q g x + cls q g z) =
      cls q g c * (cls q g v - cls q g u) ^ 2)
    (ordinate : (cls q g z - cls q g x) * (cls q g t + cls q g u) =
      (cls q g v - cls q g u) * (cls q g x - cls q g w)) :
    Specs.chord c x u z v w t := by
  spec_split
  · classes
    exact unit
  · classes
    linear_combination abscissa
  · classes
    exact ordinate

theorem tangent_of (modulus : Modulus q F R g) (member_a : Member q F R g a) (member_c : Member q F R g c)
    (member_x : Member q F R g x) (member_u : Member q F R g u) (member_w : Member q F R g w)
    (member_t : Member q F R g t) (unit : IsUnit (2 * cls q g c * cls q g u))
    (abscissa : (2 * cls q g c * cls q g u) ^ 2 * (cls q g w + cls q g x + cls q g x) =
      cls q g c * (3 * (cls q g x * cls q g x) + cls q g a) ^ 2)
    (ordinate : 2 * cls q g c * cls q g u * (cls q g t + cls q g u) =
      (3 * (cls q g x * cls q g x) + cls q g a) * (cls q g x - cls q g w)) :
    Specs.tangent a c x u w t := by
  spec_split
  · classes
    exact unit
  · classes
    linear_combination abscissa
  · classes
    exact ordinate

end Points

theorem residue_defined (a : List Int) : Specs.residue.d a := by
  intro long bounds
  have low := bounds.1
  have high := bounds.2
  have fourth : (1 : Int) ≤ 4 ∧ (4 : Int) ≤ a.length := ⟨by decide, long⟩
  have modulus : Specs.modulus.ok a := ⟨Or.inr ⟨le_rfl, by lia⟩, fourth, Or.inr ⟨by decide, by lia⟩⟩
  have representative : Specs.representative.ok a :=
    ⟨Or.inr ⟨le_rfl, by lia⟩, fourth, Or.inr ⟨by lia, le_rfl⟩⟩
  exact ⟨modulus, fun _ => ⟨representative, fun _ => ⟨representative, modulus⟩⟩⟩

theorem coordinate_defined (h x : List Int) : Specs.coordinate.d h x :=
  ⟨residue_defined x, fun residue => (residue_facts residue).modulus_defined⟩

theorem unit_defined {x : List Int} (residue : specResidue x) : Specs.residue_unit.d x := by
  have facts := residue_facts residue
  exact ⟨facts.representative_defined, facts.modulus_defined, ⟨le_rfl, by have := facts.long; lia⟩, gcd_defined _ facts.large _ _⟩

theorem curve_algebra_defined (h a b cubic : List Int) :
    Specs.curve_algebra.d h a b cubic := by
  intro modulus
  have first : (1 : Int) ≤ 1 ∧ (1 : Int) ≤ h.length := ⟨le_rfl, by have := modulus.2.1.1; lia⟩
  exact ⟨first, fun _ _ => ⟨coordinate_defined h a, fun _ => ⟨coordinate_defined h b, fun _ =>
    ⟨coordinate_defined h cubic, fun third => unit_defined third.1⟩⟩⟩⟩

theorem curve_point_defined {h a b cubic : List Int}
    (algebra : Specs.curve_algebra h a b cubic) (finite : Bool)
    (x u : List Int) :
    Specs.curve_point.d h a b cubic finite x u := by
  obtain ⟨q, F, R, g, prime, rfl, modulus, _, member_a, member_b, member_cubic, _⟩ := algebra_shape algebra
  have := prime
  refine ⟨coordinate_defined _ x, fun first => ⟨coordinate_defined _ u, fun second _ => ?_⟩⟩
  have member_x := member_of_coordinate modulus first
  have member_u := member_of_coordinate modulus second
  spec_split

section Witness

instance : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩

theorem witness_modulus : Modulus 3 0 0 [0, 1] := by
  have canonical : Canonical 3 [0, 1] := ⟨by decide, Or.inr (by decide)⟩
  exact ⟨prime_field_poly_cons (by decide) 0 0 canonical, ⟨by decide, by decide⟩, by decide⟩

theorem witness_zero : Member 3 0 0 [0, 1] [3, 0, 0, 2, 0, 1] :=
  ⟨[], Canonical.nil 3, by decide, rfl⟩

theorem witness_one : Member 3 0 0 [0, 1] [3, 0, 0, 2, 0, 1, 1] :=
  ⟨[1], ⟨by decide, Or.inr (by decide)⟩, by decide, rfl⟩

theorem witness_algebra : Specs.curve_algebra
    [3, 0, 0, 0, 1] [3, 0, 0, 2, 0, 1] [3, 0, 0, 2, 0, 1] [3, 0, 0, 2, 0, 1, 1] := by
  have unit : IsUnit (cls 3 [0, 1] [3, 0, 0, 2, 0, 1, 1]) := by
    rw [show ([3, 0, 0, 2, 0, 1, 1] : List Int) = ((3 : Nat) : Int) :: 0 :: 0 :: (([0, 1] : List Int).length : Int) ::
      ([0, 1] ++ [1]) from rfl, cls_cons, toPoly_singleton, Int.cast_one, C_1, map_one]
    exact isUnit_one
  refine ⟨witness_modulus.holds, ⟨⟨by decide, by decide⟩, by decide, fun d member => ?_⟩,
    by decide, coordinate_of_member witness_modulus witness_zero,
    coordinate_of_member witness_modulus witness_zero, coordinate_of_member witness_modulus witness_one,
    unit_holds witness_modulus witness_one unit⟩
  have bounds := mem_irange.mp member
  have head : ([3, 0, 0, 0, 1] : List Int)⟦1⟧ = 3 := rfl
  rw [head] at bounds ⊢
  obtain rfl : d = 2 := by lia
  decide

theorem witness_point : Specs.curve_point
    [3, 0, 0, 0, 1] [3, 0, 0, 2, 0, 1] [3, 0, 0, 2, 0, 1] [3, 0, 0, 2, 0, 1, 1] false [3, 0, 0, 2, 0, 1]
    [3, 0, 0, 2, 0, 1] :=
  point_of witness_modulus witness_zero witness_zero witness_one witness_zero witness_zero false
    (fun wrong => by simp at wrong)

end Witness

end Schoof
