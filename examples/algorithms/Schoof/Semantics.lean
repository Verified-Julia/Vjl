/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Residues
import Schoof.Evaluation

open Schoof.Specs renaming coefficients → specCoefficients
open Schoof.Specs renaming modulus → specModulus
open Schoof.Specs renaming representative → specRepresentative
open Schoof.Specs renaming residue_negation → residueNegation
open Schoof.Specs renaming curve_point → specCurvePoint
open Schoof.Specs renaming chord → specChord
open Schoof.Specs renaming tangent → specTangent
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial
namespace Schoof

variable {q : Nat} [Fact q.Prime] {F R : Int} {g : List Int} {a b c x u z v w t : List Int}

theorem unit_of_holds (modulus : Modulus q F R g) (member : Member q F R g a)
    (holds : Specs.residue_unit a) : IsUnit (cls q g a) := by
  obtain ⟨e, canonical, _, rfl⟩ := member
  have gcd := holds.2.2.2.2
  rw [representative_cons, modulus_cons, coefficients_cons, coefficients_cons, idx_head] at gcd
  rw [cls_cons]
  exact unit_of_gcd modulus canonical gcd

theorem chord_classes (modulus : Modulus q F R g) (member_c : Member q F R g c) (member_x : Member q F R g x)
    (member_u : Member q F R g u) (member_z : Member q F R g z) (member_v : Member q F R g v)
    (member_w : Member q F R g w) (member_t : Member q F R g t) (holds : specChord c x u z v w t) :
    IsUnit (cls q g z - cls q g x) ∧
      (cls q g z - cls q g x) ^ 2 * (cls q g w + cls q g x + cls q g z) =
        cls q g c * (cls q g v - cls q g u) ^ 2 ∧
      (cls q g z - cls q g x) * (cls q g t + cls q g u) = (cls q g v - cls q g u) * (cls q g x - cls q g w) := by
  have unit := unit_of_holds modulus (by members) holds.1.2
  have first := holds.2.1
  repeat (replace first := first.2)
  have second := holds.2.2
  repeat (replace second := second.2)
  replace first := congrArg (cls q g) first
  replace second := congrArg (cls q g) second
  classes at unit first second
  exact ⟨unit, by linear_combination first, by linear_combination second⟩

theorem tangent_classes (modulus : Modulus q F R g) (member_a : Member q F R g a) (member_c : Member q F R g c)
    (member_x : Member q F R g x) (member_u : Member q F R g u) (member_w : Member q F R g w)
    (member_t : Member q F R g t) (holds : specTangent a c x u w t) :
    IsUnit (2 * cls q g c * cls q g u) ∧
      (2 * cls q g c * cls q g u) ^ 2 * (cls q g w + cls q g x + cls q g x) =
        cls q g c * (3 * (cls q g x * cls q g x) + cls q g a) ^ 2 ∧
      2 * cls q g c * cls q g u * (cls q g t + cls q g u) =
        (3 * (cls q g x * cls q g x) + cls q g a) * (cls q g x - cls q g w) := by
  have unit := unit_of_holds modulus (by members) holds.1.2.2
  have first := holds.2.1
  repeat (replace first := first.2)
  have second := holds.2.2
  repeat (replace second := second.2)
  replace first := congrArg (cls q g) first
  replace second := congrArg (cls q g) second
  classes at unit first second
  exact ⟨unit, by linear_combination first, by linear_combination second⟩

structure Specialization (q : Nat) (g a b c : List Int) (K : Type) [Field K] where
  ev : AdjoinRoot (toPoly q g) →+* K
  root : K
  square : root ^ 2 = ev (cls q g c)
  elliptic : (curve (ev (cls q g a)) (ev (cls q g b))).IsElliptic

variable {K : Type} [Field K] [DecidableEq K]

noncomputable def Specialization.point (s : Specialization q g a b c K) (finite : Bool) (x u : List Int) :
    (curve (s.ev (cls q g a)) (s.ev (cls q g b))).Point :=
  haveI := s.elliptic
  image s.ev s.root (cls q g a) (cls q g b) finite (cls q g x) (cls q g u)

def Sum (a c : List Int) (finite : Bool) (x u : List Int) (finite' : Bool) (z v : List Int) (result : Bool)
    (w t : List Int) : Prop :=
  (¬finite = true → result = finite' ∧ w = z ∧ t = v) ∧
    (¬¬finite = true →
      (¬finite' = true → result = finite ∧ w = x ∧ t = u) ∧
        (¬¬finite' = true →
          (x = z ∧ Specs.residue_negation.ok v ∧ u = residueNegation v) ∧ ¬result = true ∨
            (¬x = z ∨ Specs.residue_negation.ok v ∧ ¬u = residueNegation v) ∧
              (x = z → result = true ∧ u = v ∧ specTangent a c x u w t) ∧
                (¬x = z → result = true ∧ specChord c x u z v w t)))

theorem Specialization.sum (s : Specialization q g a b c K) (modulus : Modulus q F R g)
    (member_a : Member q F R g a) (member_b : Member q F R g b) (member_c : Member q F R g c)
    {finite finite' result : Bool}
    (left : specCurvePoint ((q : Int) :: F :: R :: g) a b c finite x u)
    (right : specCurvePoint ((q : Int) :: F :: R :: g) a b c finite' z v)
    (value : specCurvePoint ((q : Int) :: F :: R :: g) a b c result w t)
    (cases : Sum a c finite x u finite' z v result w t) :
    s.point result w t = s.point finite x u + s.point finite' z v := by
  have := s.elliptic
  have member_x := member_of_coordinate modulus left.1
  have member_u := member_of_coordinate modulus left.2.1
  have member_z := member_of_coordinate modulus right.1
  have member_v := member_of_coordinate modulus right.2.1
  have member_w := member_of_coordinate modulus value.1
  have member_t := member_of_coordinate modulus value.2.1
  obtain ⟨infinite, both⟩ := cases
  cases finite with
  | false =>
    obtain ⟨rfl, rfl, rfl⟩ := infinite (by decide)
    simp only [Specialization.point, image_false, zero_add]
  | true =>
    obtain ⟨infinite', both⟩ := both (by decide)
    cases finite' with
    | false =>
      obtain ⟨rfl, rfl, rfl⟩ := infinite' (by decide)
      simp only [Specialization.point, image_false, add_zero]
    | true =>
      have first := point_equation modulus member_a member_b member_c left
      have second := point_equation modulus member_a member_b member_c right
      rcases both (by decide) with ⟨⟨rfl, _, opposite⟩, vanishes⟩ | ⟨_, tangent, chord⟩
      · have flag : result = false := by simpa using vanishes
        subst flag
        have negated := (eq_negation modulus member_u member_v).mp opposite
        simp only [Specialization.point]
        rw [image_false, image_opposite s.square first (by rw [negated, neg_neg])]
      · by_cases same : x = z
        · subst same
          obtain ⟨rfl, rfl, holds⟩ := tangent rfl
          obtain ⟨unit, abscissa, ordinate⟩ :=
            tangent_classes modulus member_a member_c member_x member_u member_w member_t holds
          exact (image_tangent s.square first unit abscissa ordinate).symm
        · obtain ⟨rfl, holds⟩ := chord same
          obtain ⟨unit, abscissa, ordinate⟩ :=
            chord_classes modulus member_c member_x member_u member_z member_v member_w member_t holds
          exact (image_chord s.square first second unit abscissa ordinate).symm

def Double (a c : List Int) (finite : Bool) (x u : List Int) (result : Bool) (w t : List Int) : Prop :=
  (¬finite = true → result = finite ∧ w = x ∧ t = u) ∧
    (¬¬finite = true →
      (¬finite = true → result = finite ∧ w = x ∧ t = u) ∧
        (¬¬finite = true →
          (True ∧ Specs.residue_negation.ok u ∧ u = residueNegation u) ∧ ¬result = true ∨
            (¬True ∨ Specs.residue_negation.ok u ∧ ¬u = residueNegation u) ∧
              (True → result = true ∧ True ∧ specTangent a c x u w t) ∧
                (¬True → result = true ∧ specChord c x u x u w t)))

theorem Sum.of_double {finite result : Bool} (double : Double a c finite x u result w t) :
    Sum a c finite x u finite x u result w t := by
  unfold Sum
  simp only
  exact double

omit [Fact q.Prime] in
theorem algebra_frame {h : List Int} (shape : h = (q : Int) :: F :: R :: g)
    (holds : Specs.curve_algebra h a b c) :
    Modulus q F R g ∧ Member q F R g a ∧ Member q F R g b ∧ Member q F R g c := by
  obtain ⟨q', F', R', g', _, same, modulus, _, member_a, member_b, member_c, _⟩ := algebra_shape holds
  obtain ⟨rfl, rfl, rfl, rfl⟩ : q' = q ∧ F' = F ∧ R' = R ∧ g' = g := by simpa using same.symm.trans shape
  exact ⟨modulus, member_a, member_b, member_c⟩

section Steps

variable {G : Type*} [AddCommGroup G] {A B N : G} {m : Int}

theorem step_odd (positive : 0 < m) (odd : ¬m.tmod 2 = 0) (held : A + m.toNat • B = N) :
    A + B + (m / 2).toNat • (B + B) = N := by
  have parity : m % 2 = 1 := by
    rw [Int.tmod_eq_emod_of_nonneg positive.le] at odd
    lia
  have count : m.toNat = (m / 2).toNat * 2 + 1 := by lia
  rw [← held, count, ← two_nsmul, smul_smul, add_nsmul, one_nsmul]
  abel

theorem step_last (positive : 0 < m) (stop : ¬0 < m / 2) (held : A + m.toNat • B = N) :
    A + B + (m / 2).toNat • B = N := by
  have one : m.toNat = 1 := by lia
  have zero : (m / 2).toNat = 0 := by lia
  rw [← held, one, zero, zero_nsmul, one_nsmul, add_zero]

theorem step_even (positive : 0 < m) (even : m.tmod 2 = 0) (held : A + m.toNat • B = N) :
    A + (m / 2).toNat • (B + B) = N := by
  have parity : m % 2 = 0 := by
    rw [Int.tmod_eq_emod_of_nonneg positive.le] at even
    exact even
  have count : m.toNat = (m / 2).toNat * 2 := by lia
  rw [← held, count, ← two_nsmul, smul_smul]

theorem step_none (positive : 0 < m) (even : m.tmod 2 = 0) (stop : ¬0 < m / 2) : False := by
  rw [Int.tmod_eq_emod_of_nonneg positive.le] at even
  lia

end Steps

end Schoof
