/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Program
import Schoof.Cardinality

open Schoof.Specs renaming cardinality → specCardinality
open Schoof.Specs renaming curve_input → specCurveInput
open Schoof.Specs renaming curve_algebra → specCurveAlgebra
open Schoof.Specs renaming curve_point → specCurvePoint
open Schoof.Specs renaming proper_factor → specProperFactor
open Schoof.Specs renaming coefficients → specCoefficients
open Schoof.Specs renaming polyrem → specRem
open Schoof.Specs renaming modulus → specModulus
open Schoof.Specs renaming representative → specRepresentative
open Schoof.Specs renaming reduce → specReduce
open Schoof.Specs renaming addmod → specAdd
open Schoof.Specs renaming scalemod → specScale
open Schoof.Specs renaming powcoeffs → specPow
open Schoof.Specs renaming powmod → specPowmod
open Schoof.Specs renaming monic → specMonic
open Schoof.Specs renaming residue_product → residueProduct
open Schoof.Specs renaming division_coefficients → specDivision
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial
open WeierstrassCurve Affine
namespace Schoof

section Lists

theorem poly_shape {f : List Int} {x y z : Int} (long : (f.length : Int) ≥ 3) (first : f⟦1⟧ = x)
    (second : f⟦2⟧ = y) (third : f⟦3⟧ = z) : f = x :: y :: z :: specCoefficients f := by
  rcases f with _ | ⟨u, _ | ⟨v, _ | ⟨w, rest⟩⟩⟩
  · simp at long
  · simp at long
  · simp at long
  · have last : (u :: v :: w :: rest)⟦3⟧ = w := rfl
    rw [coefficients_cons, ← first, ← second, ← third, idx_head, idx_second, last]

theorem idx_last_cons (x y z : Int) {d : List Int} (nonempty : d ≠ []) :
    (x :: y :: z :: d)⟦((x :: y :: z :: d).length : Int)⟧ = d⟦(d.length : Int)⟧ := by
  have positive := List.length_pos_iff.mpr nonempty
  rw [show (((x :: y :: z :: d).length : Nat) : Int) = (d.length : Int) + 3 by
    simp only [List.length_cons]; lia]
  unfold idx
  rw [show (d.length : Int) + 3 - 1 = ((d.length - 1 + 3 : Nat) : Int) by lia,
    show (d.length : Int) - 1 = ((d.length - 1 : Nat) : Int) by lia]
  rfl

theorem modulus_of {q : ℕ} {g : List Int} (large : (2 : Int) ≤ q) (F R : Int) (canonical : Canonical q g)
    (long : 2 ≤ g.length) (short : g.length ≤ 20000) (monic : g⟦(g.length : Int)⟧ = 1) : Modulus q F R g := by
  have nonempty : g ≠ [] := by
    rintro rfl
    simp at long
  have limit : IntTy.i64.max.tdiv 2 = 4611686018427387903 := by decide
  refine ⟨prime_field_poly_cons large F R canonical, ⟨?_, ?_⟩, ?_⟩
  · simp only [List.length_cons]; lia
  · simp only [List.length_cons]; lia
  · rw [idx_last_cons _ _ _ nonempty]
    exact monic

end Lists

section Frobenius

theorem frobenius_curve {q : ℕ} [Fact q.Prime] {T : Type*} [CommRing T] [Algebra (ZMod q) T] (A B : ZMod q)
    {m : ℕ} (half : q = 2 * m + 1) {c x u : T}
    (holds : c * u ^ 2 = x ^ 3 + algebraMap (ZMod q) T A * x + algebraMap (ZMod q) T B) :
    c * (c ^ m * u ^ q) ^ 2 = (x ^ q) ^ 3 + algebraMap (ZMod q) T A * x ^ q + algebraMap (ZMod q) T B := by
  rcases subsingleton_or_nontrivial T with trivial | nontrivial
  · exact Subsingleton.elim _ _
  · have : CharP T q := charP_of_injective_algebraMap (algebraMap (ZMod q) T).injective q
    have key : c * (c ^ m * u ^ q) ^ 2 = (c * u ^ 2) ^ q := by
      rw [half]
      ring
    rw [key, holds, add_pow_char, add_pow_char, mul_pow, ← map_pow, ← map_pow, ZMod.pow_card, ZMod.pow_card]
    ring

end Frobenius

structure Setting (q : ℕ) (c : List Int) (a b : Int) (n : ℕ) : Prop where
  input : specCurveInput q a b
  canonical : Canonical q c
  long : 2 ≤ c.length
  short : c.length ≤ 20000
  prime : n.Prime
  low : 3 ≤ n
  distinct : n ≠ q
  divides : toPoly q c ∣ (curve ((a : Int) : ZMod q) ((b : Int) : ZMod q)).preΨ n

abbrev ringModulus (q : ℕ) (F R : Int) (c : List Int) : List Int :=
  (q : Int) :: F :: R :: specMonic c q

def generatorClass (q : ℕ) (F R : Int) (c : List Int) : List Int :=
  specReduce (ringModulus q F R c) [0, 1]

def constantClass (q : ℕ) (F R : Int) (c : List Int) (t : Int) : List Int :=
  specReduce (ringModulus q F R c) (specScale t (specPow [0, 1] 0 q) q)

def unitClass (q : ℕ) (F R : Int) (c : List Int) : List Int :=
  specReduce (ringModulus q F R c) (specPow [0, 1] 0 q)

def cubicClass (q : ℕ) (F R : Int) (c : List Int) (a b : Int) : List Int :=
  specReduce (ringModulus q F R c) (specAdd (specAdd (specPow [0, 1] 3 q) (specScale a [0, 1] q) q) [b] q)

def residuePower (y : List Int) (k : Int) : List Int :=
  specReduce (specModulus y) (specPowmod (specCoefficients (specRepresentative y)) k
    (specCoefficients (specModulus y)) y⟦1⟧)

theorem power_fold (y : List Int) (k : Int) :
    specReduce (specModulus y) (specPowmod (specCoefficients (specRepresentative y)) k
      (specCoefficients (specModulus y)) y⟦1⟧) = residuePower y k :=
  rfl

theorem generator_fold (q : ℕ) (F R : Int) (c : List Int) :
    specReduce ((q : Int) :: F :: R :: specMonic c q) [0, 1] = generatorClass q F R c :=
  rfl

theorem constant_fold (q : ℕ) (F R : Int) (c : List Int) (t : Int) :
    specReduce ((q : Int) :: F :: R :: specMonic c q) (specScale t (specPow [0, 1] 0 q) q) =
      constantClass q F R c t :=
  rfl

theorem unit_fold (q : ℕ) (F R : Int) (c : List Int) :
    specReduce ((q : Int) :: F :: R :: specMonic c q) (specPow [0, 1] 0 q) = unitClass q F R c :=
  rfl

theorem cubic_fold (q : ℕ) (F R : Int) (c : List Int) (a b : Int) :
    specReduce ((q : Int) :: F :: R :: specMonic c q)
      (specAdd (specAdd (specPow [0, 1] 3 q) (specScale a [0, 1] q) q) [b] q) = cubicClass q F R c a b :=
  rfl

theorem residue_power {q : ℕ} [Fact q.Prime] {F R : Int} {g : List Int} (modulus : Modulus q F R g) {y : List Int}
    (member : Member q F R g y) (k : Int) :
    Member q F R g (residuePower y k) ∧ cls q g (residuePower y k) = cls q g y ^ k.toNat :=
  power_member modulus member k

attribute [irreducible] generatorClass constantClass unitClass cubicClass residuePower

section Stage

variable {q n : ℕ} {c : List Int} {a b : Int}

theorem Setting.fact (setting : Setting q c a b n) : Fact q.Prime :=
  ⟨by simpa using input_prime setting.input⟩

theorem Setting.large (setting : Setting q c a b n) : (5 : Int) ≤ q :=
  setting.input.1.1

theorem Setting.nonempty (setting : Setting q c a b n) : c ≠ [] := by
  rintro rfl
  have := setting.long
  simp at this

theorem Setting.half (setting : Setting q c a b n) : ∃ m : ℕ, q = 2 * m + 1 := by
  have := setting.fact
  have large := setting.large
  exact (Fact.out : q.Prime).odd_of_ne_two (by lia)

theorem Setting.odd (setting : Setting q c a b n) : Odd n :=
  setting.prime.odd_of_ne_two (by have := setting.low; lia)

theorem Setting.invertible (setting : Setting q c a b n) : (n : ZMod q) ≠ 0 := by
  have := setting.fact
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro divides
  exact setting.distinct ((Nat.prime_dvd_prime_iff_eq Fact.out setting.prime).mp divides).symm

theorem Setting.elliptic (setting : Setting q c a b n) :
    (curve ((a : Int) : ZMod q) ((b : Int) : ZMod q)).IsElliptic := by
  have := setting.fact
  exact input_elliptic q setting.input

theorem Setting.modulus (setting : Setting q c a b n) (F R : Int) : Modulus q F R (specMonic c q) := by
  have := setting.fact
  have large := setting.large
  exact modulus_of (by lia) F R (monic_canonical q setting.canonical) (by rw [monic_length]; exact setting.long)
    (by rw [monic_length]; exact setting.short) (monic_last setting.canonical setting.nonempty)

theorem Setting.monic_divides (setting : Setting q c a b n) :
    toPoly q (specMonic c q) ∣ (curve ((a : Int) : ZMod q) ((b : Int) : ZMod q)).preΨ n := by
  have := setting.fact
  rw [(toPoly_monic q setting.canonical setting.nonempty).1]
  exact (IsUnit.mul_left_dvd (Polynomial.isUnit_C.mpr
    (IsUnit.mk0 _ (inv_ne_zero (setting.canonical.leading setting.nonempty))))).mpr setting.divides

theorem Setting.generator (setting : Setting q c a b n) (F R : Int) :
    Member q F R (specMonic c q) (generatorClass q F R c) ∧
      cls q (specMonic c q) (generatorClass q F R c) = AdjoinRoot.root (toPoly q (specMonic c q)) := by
  have := setting.fact
  have large := setting.large
  unfold generatorClass
  obtain ⟨member, value⟩ := reduce_member (setting.modulus F R) (x_canonical (p := q) (by lia)).reduced
  refine ⟨member, ?_⟩
  rw [value, ← AdjoinRoot.mk_X]
  congr 1
  simp [toPoly_cons, toPoly_nil]

theorem unit_poly (q : ℕ) [Fact q.Prime] : toPoly q (specPow [0, 1] 0 q) = 1 := by
  rw [(pow_total q [0, 1] 0).2.1]
  simp

theorem Setting.constant (setting : Setting q c a b n) (F R t : Int) :
    Member q F R (specMonic c q) (constantClass q F R c t) ∧
      cls q (specMonic c q) (constantClass q F R c t) = AdjoinRoot.of (toPoly q (specMonic c q)) (t : ZMod q) := by
  have := setting.fact
  unfold constantClass
  obtain ⟨member, value⟩ := reduce_member (setting.modulus F R) (scale_canonical q t (specPow [0, 1] 0 q)).reduced
  refine ⟨member, ?_⟩
  rw [value, toPoly_scale, unit_poly, mul_one, AdjoinRoot.mk_C]

theorem Setting.unit (setting : Setting q c a b n) (F R : Int) :
    Member q F R (specMonic c q) (unitClass q F R c) ∧ cls q (specMonic c q) (unitClass q F R c) = 1 := by
  have := setting.fact
  unfold unitClass
  obtain ⟨member, value⟩ := reduce_member (setting.modulus F R) (pow_canonical q [0, 1] 0).reduced
  refine ⟨member, ?_⟩
  rw [value, unit_poly, map_one]

theorem Setting.cubic (setting : Setting q c a b n) (F R : Int) :
    Member q F R (specMonic c q) (cubicClass q F R c a b) ∧
      cls q (specMonic c q) (cubicClass q F R c a b) =
        AdjoinRoot.mk (toPoly q (specMonic c q)) (X ^ 3 + C ((a : Int) : ZMod q) * X + C ((b : Int) : ZMod q)) := by
  have := setting.fact
  unfold cubicClass
  obtain ⟨member, value⟩ := reduce_member (setting.modulus F R)
    (add_canonical q (specAdd (specPow [0, 1] 3 q) (specScale a [0, 1] q) q) [b]).reduced
  refine ⟨member, ?_⟩
  rw [value, toPoly_add, toPoly_add, toPoly_scale, (pow_total q [0, 1] 3).2.1, toPoly_singleton]
  congr 1
  simp [toPoly_cons, toPoly_nil]

theorem Setting.constants (setting : Setting q c a b n) (F R : Int) :
    Constants q (specMonic c q) (constantClass q F R c a) (constantClass q F R c b) (a : ZMod q) (b : ZMod q) :=
  ⟨(setting.constant F R a).2, (setting.constant F R b).2⟩

theorem Setting.unit_cubic (setting : Setting q c a b n) (F R : Int) :
    IsUnit (cls q (specMonic c q) (cubicClass q F R c a b)) := by
  have := setting.fact
  have := setting.elliptic
  rw [(setting.cubic F R).2]
  exact cubic_unit setting.odd setting.monic_divides

theorem Setting.algebra (setting : Setting q c a b n) (F R : Int) :
    specCurveAlgebra (ringModulus q F R c) (constantClass q F R c a) (constantClass q F R c b)
      (cubicClass q F R c a b) := by
  have := setting.fact
  have large := setting.large
  have modulus := setting.modulus F R
  have first : (1 : Int) ≤ 1 ∧ (1 : Int) ≤ (ringModulus q F R c).length := by
    simp only [List.length_cons]
    lia
  refine ⟨modulus.holds, ⟨first, ?_⟩, ?_, coordinate_of_member modulus (setting.constant F R a).1,
    coordinate_of_member modulus (setting.constant F R b).1, coordinate_of_member modulus (setting.cubic F R).1,
    unit_holds modulus (setting.cubic F R).1 (setting.unit_cubic F R)⟩
  · rw [idx_head]
    exact ⟨by lia, setting.input.1.2⟩
  · rw [idx_head]
    lia

abbrev frobeniusAbscissa (q : ℕ) (F R : Int) (c : List Int) : List Int :=
  residuePower (generatorClass q F R c) q

abbrev frobeniusOrdinate (q : ℕ) (F R : Int) (c : List Int) (a b : Int) : List Int :=
  residuePower (cubicClass q F R c a b) (((q : Int) - 1).tdiv 2)

abbrev twiceAbscissa (q : ℕ) (F R : Int) (c : List Int) : List Int :=
  residuePower (frobeniusAbscissa q F R c) q

abbrev twiceOrdinate (q : ℕ) (F R : Int) (c : List Int) (a b : Int) : List Int :=
  residueProduct (residuePower (frobeniusOrdinate q F R c a b) q) (frobeniusOrdinate q F R c a b)

theorem Setting.points (setting : Setting q c a b n) (F R : Int) {m : ℕ} (half : q = 2 * m + 1) :
    specCurvePoint (ringModulus q F R c) (constantClass q F R c a) (constantClass q F R c b) (cubicClass q F R c a b)
        true (generatorClass q F R c) (unitClass q F R c) ∧
      specCurvePoint (ringModulus q F R c) (constantClass q F R c a) (constantClass q F R c b)
        (cubicClass q F R c a b) true (frobeniusAbscissa q F R c) (frobeniusOrdinate q F R c a b) ∧
      specCurvePoint (ringModulus q F R c) (constantClass q F R c a) (constantClass q F R c b)
        (cubicClass q F R c a b) true (twiceAbscissa q F R c) (twiceOrdinate q F R c a b) ∧
      cls q (specMonic c q) (frobeniusAbscissa q F R c) = cls q (specMonic c q) (generatorClass q F R c) ^ q ∧
      cls q (specMonic c q) (frobeniusOrdinate q F R c a b) = cls q (specMonic c q) (cubicClass q F R c a b) ^ m ∧
      cls q (specMonic c q) (twiceAbscissa q F R c) = cls q (specMonic c q) (frobeniusAbscissa q F R c) ^ q ∧
      cls q (specMonic c q) (twiceOrdinate q F R c a b) =
        cls q (specMonic c q) (frobeniusOrdinate q F R c a b) ^ q *
          cls q (specMonic c q) (frobeniusOrdinate q F R c a b) := by
  have fact := setting.fact
  have modulus := setting.modulus F R
  obtain ⟨member_z, cls_z⟩ := setting.generator F R
  obtain ⟨member_a, cls_a⟩ := setting.constant F R a
  obtain ⟨member_b, cls_b⟩ := setting.constant F R b
  obtain ⟨member_c, cls_c⟩ := setting.cubic F R
  obtain ⟨member_o, cls_o⟩ := setting.unit F R
  have exponent : (((q : Int) - 1).tdiv 2).toNat = m := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by lia)]
    lia
  obtain ⟨member_fz, cls_fz⟩ := residue_power modulus member_z q
  obtain ⟨member_fv, cls_fv⟩ := residue_power modulus member_c (((q : Int) - 1).tdiv 2)
  rw [Int.toNat_natCast] at cls_fz
  rw [exponent] at cls_fv
  obtain ⟨member_tz, cls_tz⟩ := residue_power modulus member_fz q
  obtain ⟨member_power, cls_power⟩ := residue_power modulus member_fv q
  rw [Int.toNat_natCast] at cls_tz cls_power
  obtain ⟨member_tv, cls_tv⟩ := product_member modulus member_power member_fv
  rw [cls_power] at cls_tv
  have algebra_a : cls q (specMonic c q) (constantClass q F R c a) =
      algebraMap (ZMod q) (AdjoinRoot (toPoly q (specMonic c q))) (a : ZMod q) := by
    rw [cls_a, AdjoinRoot.algebraMap_eq]
  have algebra_b : cls q (specMonic c q) (constantClass q F R c b) =
      algebraMap (ZMod q) (AdjoinRoot (toPoly q (specMonic c q))) (b : ZMod q) := by
    rw [cls_b, AdjoinRoot.algebraMap_eq]
  have generic : cls q (specMonic c q) (cubicClass q F R c a b) * cls q (specMonic c q) (unitClass q F R c) ^ 2 =
      cls q (specMonic c q) (generatorClass q F R c) ^ 3 +
        cls q (specMonic c q) (constantClass q F R c a) * cls q (specMonic c q) (generatorClass q F R c) +
        cls q (specMonic c q) (constantClass q F R c b) := by
    rw [cls_o, one_pow, mul_one, cls_c, cls_z, cls_a, cls_b]
    simp only [map_add, map_mul, map_pow, AdjoinRoot.mk_X, AdjoinRoot.mk_C]
  have first := frobenius_curve (a : ZMod q) (b : ZMod q) half (by rw [← algebra_a, ← algebra_b]; exact generic)
  rw [cls_o, one_pow, mul_one, ← algebra_a, ← algebra_b] at first
  have image : cls q (specMonic c q) (cubicClass q F R c a b) *
      cls q (specMonic c q) (frobeniusOrdinate q F R c a b) ^ 2 =
      cls q (specMonic c q) (frobeniusAbscissa q F R c) ^ 3 +
        cls q (specMonic c q) (constantClass q F R c a) * cls q (specMonic c q) (frobeniusAbscissa q F R c) +
        cls q (specMonic c q) (constantClass q F R c b) := by
    rw [cls_fv, cls_fz]
    exact first
  have second := frobenius_curve (a : ZMod q) (b : ZMod q) half (by rw [← algebra_a, ← algebra_b]; exact image)
  rw [← algebra_a, ← algebra_b] at second
  refine ⟨point_of modulus member_a member_b member_c member_z member_o true fun _ => generic,
    point_of modulus member_a member_b member_c member_fz member_fv true fun _ => image,
    point_of modulus member_a member_b member_c member_tz member_tv true fun _ => ?_, cls_fz, cls_fv, cls_tz,
    cls_tv⟩
  rw [cls_tv, cls_tz, mul_comm (cls q (specMonic c q) (frobeniusOrdinate q F R c a b) ^ q)]
  rw [← cls_fv] at second
  exact second

theorem Setting.odd_characteristic (setting : Setting q c a b n) : q ≠ 2 := by
  have large := setting.large
  lia

theorem halved {m : ℕ} (half : q = 2 * m + 1) : (q - 1) / 2 = m := by
  lia

theorem Setting.nonzero (setting : Setting q c a b n) : (n : Int) ≠ 0 := by
  have low := setting.low
  lia

theorem Setting.residue (setting : Setting q c a b n) : ((((q : Int).fmod n).toNat : ℕ) : ℤ) = (q : ℤ) % n := by
  have low := setting.low
  rw [Int.fmod_eq_emod_of_nonneg _ (by lia), Int.toNat_of_nonneg (Int.emod_nonneg _ setting.nonzero)]

theorem Setting.prepared (setting : Setting q c a b n) (F R : Int) {found finite : Bool} {w t x' u' : List Int}
    (multiple : specCurvePoint (ringModulus q F R c) (constantClass q F R c a) (constantClass q F R c b)
      (cubicClass q F R c a b) found x' u')
    (multiplied : Multiplied (ringModulus q F R c, constantClass q F R c a, constantClass q F R c b,
      cubicClass q F R c a b, ()) ((q : Int).fmod n) (true, generatorClass q F R c, unitClass q F R c, ()) found x' u'
      0 (true, generatorClass q F R c, unitClass q F R c, ()))
    (target : specCurvePoint (ringModulus q F R c) (constantClass q F R c a) (constantClass q F R c b)
      (cubicClass q F R c a b) finite w t)
    (sum : Sum (constantClass q F R c a) (cubicClass q F R c a b) true (twiceAbscissa q F R c)
      (twiceOrdinate q F R c a b) found x' u' finite w t) :
    Probing q a b n ((ringModulus q F R c, constantClass q F R c a, constantClass q F R c b,
        cubicClass q F R c a b, ()),
      (true, frobeniusAbscissa q F R c, frobeniusOrdinate q F R c a b, ()), (finite, w, t, ()),
      (false, generatorClass q F R c, generatorClass q F R c, ()), ()) 0 := by
  have fact := setting.fact
  have elliptic := setting.elliptic
  obtain ⟨m, half⟩ := setting.half
  have odd := setting.odd_characteristic
  have exponent : (q - 1) / 2 = m := halved half
  have nonzero := setting.nonzero
  have value := setting.residue
  have modulus := setting.modulus F R
  obtain ⟨member_z, cls_z⟩ := setting.generator F R
  obtain ⟨member_a, cls_a⟩ := setting.constant F R a
  obtain ⟨member_b, cls_b⟩ := setting.constant F R b
  obtain ⟨member_c, cls_c⟩ := setting.cubic F R
  obtain ⟨member_o, cls_o⟩ := setting.unit F R
  have constants := setting.constants F R
  obtain ⟨generic, frobenius, twice, fz, fv, tz, tv⟩ := setting.points F R half
  have divides := setting.monic_divides
  have single : ∀ s : Specialization q (specMonic c q) (constantClass q F R c a) (constantClass q F R c b)
      (cubicClass q F R c a b) (AlgebraicClosure (ZMod q)),
      s.point true (frobeniusAbscissa q F R c) (frobeniusOrdinate q F R c a b) =
        s.frobenius constants (s.point true (generatorClass q F R c) (unitClass q F R c)) := fun s =>
    s.point_frobenius constants modulus member_a member_b member_c odd generic frobenius fz
      (by rw [fv, cls_o, one_pow, mul_one, exponent])
  have search : Search q (specMonic c q) (constantClass q F R c a) (constantClass q F R c b) (cubicClass q F R c a b)
      (AlgebraicClosure (ZMod q)) (a : ZMod q) (b : ZMod q) F R n (generatorClass q F R c) (unitClass q F R c)
      (frobeniusAbscissa q F R c) (frobeniusOrdinate q F R c a b) finite w t := by
    refine ⟨modulus, member_a, member_b, member_c, setting.unit_cubic F R, constants,
      separable_of_dvd setting.odd setting.invertible divides, setting.prime, setting.odd, generic, frobenius,
      target, fun s => ?_, single, fun s => ?_⟩
    · exact s.torsion constants modulus member_a member_b member_c setting.odd generic cls_z divides
    · have total := s.sum modulus member_a member_b member_c twice multiple target sum
      have scaled := multiplied q F R (specMonic c q) fact rfl (AlgebraicClosure (ZMod q)) inferInstance
        inferInstance s
      simp only [Int.toNat_zero, zero_nsmul, add_zero] at scaled
      have double := s.point_frobenius constants modulus member_a member_b member_c odd frobenius twice tz
        (by rw [tv, exponent, ← fv, mul_comm])
      rw [total, double, single s, scaled, ← value, natCast_zsmul]
  refine ⟨q, n, m, F, R, specMonic c q, generatorClass q F R c, unitClass q F R c, fact, elliptic, rfl, rfl, half,
    rfl, rfl, setting.algebra F R, search, le_rfl,
    Reached.start (point_of modulus member_a member_b member_c member_z member_z false
      (fun finite => absurd finite (by decide))), Int.emod_nonneg _ nonzero, ?_⟩
  unfold frobeniusTrace
  rw [cardinality_eq_points q a b]

theorem Setting.factor (setting : Setting q c a b n) (F R : Int) {f : List Int}
    (proper : specProperFactor (ringModulus q F R c) f) :
    f = (q : Int) :: F :: R :: specCoefficients f ∧ Canonical q (specCoefficients f) ∧
      2 ≤ (specCoefficients f).length ∧ f.length < 3 + c.length ∧
      toPoly q (specCoefficients f) ∣ (curve ((a : Int) : ZMod q) ((b : Int) : ZMod q)).preΨ n := by
  have := setting.fact
  obtain ⟨residue, ⟨-, poly, ⟨-, -, first⟩, ⟨-, -, second⟩, ⟨-, -, third⟩⟩, shorter, -, remainder⟩ := proper
  rw [idx_head] at first
  rw [idx_second] at second
  have last : f⟦3⟧ = R := third.symm
  have shape := poly_shape poly.1 first.symm second.symm last
  have canonical : Canonical q (specCoefficients f) := by
    have holds := poly.2.2
    rw [← first] at holds
    exact canonical_of_holds holds
  have long : 2 ≤ (specCoefficients f).length := by
    have five := residue.2.1.1
    have := coefficients_cast poly.1
    lia
  have nonempty : specCoefficients f ≠ [] := by
    intro nil
    rw [nil] at long
    simp at long
  refine ⟨shape, canonical, long, ?_, ?_⟩
  · simp only [List.length_cons, monic_length] at shorter
    lia
  · rw [coefficients_cons, idx_head] at remainder
    have zero := toPoly_rem q canonical nonempty (specMonic c q)
    rw [remainder, toPoly_nil] at zero
    exact (EuclideanDomain.mod_eq_zero.mp zero.symm).trans setting.monic_divides

theorem initial_factor (input : specCurveInput q a b) (prime : n.Prime) (low : 3 ≤ n) (high : n ≤ 113)
    (distinct : n ≠ q) :
    Canonical q (specDivision a b n q) ∧ 2 ≤ (specDivision a b n q).length ∧
      (specDivision a b n q).length ≤ 19000 ∧
      toPoly q (specDivision a b n q) ∣ (curve ((a : Int) : ZMod q) ((b : Int) : ZMod q)).preΨ n := by
  have fact : Fact q.Prime := ⟨by simpa using input_prime input⟩
  obtain ⟨-, canonical, value⟩ := division_total q a b n
  have invertible : (n : ZMod q) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro divides
    exact distinct ((Nat.prime_dvd_prime_iff_eq Fact.out prime).mp divides).symm
  have positive := (curve ((a : Int) : ZMod q) ((b : Int) : ZMod q)).natDegree_preΨ'_pos (by lia : 2 < n) invertible
  have nonempty := division_ne_nil q a b n (ne_zero_of_natDegree_gt positive)
  have degree := canonical.natDegree nonempty
  rw [value] at degree
  have length := division_length q a b n
  have square : n ^ 2 ≤ 113 ^ 2 := Nat.pow_le_pow_left high 2
  exact ⟨canonical, by lia, by lia, division_dvd q a b (dvd_refl _)⟩

end Stage

end Schoof
