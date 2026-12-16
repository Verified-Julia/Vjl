/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Program

open Schoof.Specs renaming coefficients → specCoefficients
open Schoof.Specs renaming polyrem → specRem
open Schoof.Specs renaming modulus → specModulus
open Schoof.Specs renaming representative → specRepresentative
open Schoof.Specs renaming polygcd → specGcd
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial
namespace Schoof

set_option hygiene false in
macro "points_setup" : tactic => `(tactic| (
  obtain ⟨h, a, b, cubic, _⟩ := algebra
  dsimp only at *
  obtain ⟨q, F, R, g, prime, rfl, modulus, odd, member_a, member_b, member_cubic, unit⟩ := algebra_shape pre₁
  have := prime
  have large := modulus.large))

set_option hygiene false in
macro "add_setup" : tactic => `(tactic| (
  obtain ⟨h, a, b, cubic, _⟩ := algebra
  obtain ⟨finite, x, u, _⟩ := left
  obtain ⟨finite', z, v, _⟩ := right
  dsimp only at *
  obtain ⟨q, F, R, g, prime, rfl, modulus, odd, member_a, member_b, member_cubic, unit⟩ := algebra_shape pre₁
  have := prime
  have member_x := member_of_coordinate modulus pre₂.1
  have member_u := member_of_coordinate modulus pre₂.2.1
  have member_z := member_of_coordinate modulus pre₃.1
  have member_v := member_of_coordinate modulus pre₃.2.1
  simp only [Obl, sum_fold, difference_fold, product_fold, multiple_fold, negation_fold] at *
  subst_vars
  try simp only [decide_eq_true_eq, Bool.true_eq, Classical.not_not] at *
  try obtain ⟨to_true, to_false, to_refused⟩ := reciprocal_post q F R g prime rfl modulus))

set_option maxHeartbeats 4000000 in
theorem reciprocal.proof : reciprocal.Obligations := by
  vjl_auto2
  all_goals
    points_setup
    obtain ⟨c, canonical, short, rfl⟩ := member_of_coordinate modulus pre₂
    have common := gcd_canonical q canonical modulus.canonical
    subst_vars
    simp only [Obl, representative_cons, coefficients_cons, modulus_cons, in_ring_cons, idx_head,
      List.length_cons] at *
    have proper : (specGcd c g q).length < g.length := by
      by_contra full
      exact pre₃ (zero_of_gcd_full modulus canonical short (by lia))
    first
      | exact pre₂.1
      | exact same_ring_cons large F R canonical modulus.canonical
      | exact prime_field_poly_cons large F R common
      | exact prime_field_poly_cons large F R modulus.canonical
      | exact ⟨⟨le_rfl, by lia⟩, pre₁.2.1.2⟩
      | assumption
      | exact gcd_one canonical modulus.canonical (by lia)
      | lia
      | (unfold Reciprocal
         intro q' F' R' g' _ shape _
         obtain ⟨rfl, rfl, rfl, rfl⟩ : q = q' ∧ F = F' ∧ R = R' ∧ g = g' := by simpa using shape
         refine ⟨fun _ => ?_, fun wrong => by simp at wrong, fun wrong => by simp at wrong⟩
         obtain ⟨e, _, _, rfl⟩ := member_of_same_ring modulus ⟨c, canonical, short, rfl⟩ lib_inv__EuclideanRingResidueRingElem_FqPolyRingElem_post₁
         simp only [representative_cons, coefficients_cons] at lib_inv__EuclideanRingResidueRingElem_FqPolyRingElem_post₉
         refine ⟨⟨e, by assumption, by assumption, rfl⟩, ?_⟩
         rw [cls_cons, cls_cons]
         exact inverse_class modulus lib_inv__EuclideanRingResidueRingElem_FqPolyRingElem_post₉)
      | (unfold Reciprocal
         intro q' F' R' g' _ shape _
         obtain ⟨rfl, rfl, rfl, rfl⟩ : q = q' ∧ F = F' ∧ R = R' ∧ g = g' := by simpa using shape
         refine ⟨fun wrong => by simp at wrong, fun _ => factor_of_gcd modulus canonical (by lia) proper,
           fun _ unit => ?_⟩
         rw [cls_cons] at unit
         have one := congrArg List.length (gcd_of_unit modulus canonical unit)
         simp only [List.length_cons, List.length_nil] at one
         lia)

set_option maxHeartbeats 8000000 in
theorem add.proof : add.Obligations := by
  vjl_auto2
  all_goals add_setup
  all_goals try (first
    | with_reducible exact same_of_members modulus (by members) (by members)
    | with_reducible exact residue_of_member modulus (by members)
    | with_reducible exact coordinate_of_member modulus (by members)
    | with_reducible exact fun _ => to_false (Bool.eq_false_iff.mpr (by assumption)))
  case «add.entry.post.1» =>
    exact fun _ => ⟨point_of modulus member_a member_b member_cubic member_x member_u false
        (fun wrong => by simp at wrong),
      fun wrong => absurd trivial wrong, fun _ => ⟨fun wrong => absurd trivial wrong, fun _ =>
        Or.inl ⟨⟨by assumption, negation_defined modulus member_v, by assumption⟩, by decide⟩⟩⟩
  case «add.entry.pre.reciprocal.3» =>
    refine nonzero_of_class (by members) fun zero => ?_
    classes at zero
    exact absurd (cls_injective modulus member_u member_v (sub_eq_zero.mp zero)) (by assumption)
  case «add.entry.goal» =>
    have left := point_equation modulus member_a member_b member_cubic pre₂
    have right := point_equation modulus member_a member_b member_cubic pre₃
    obtain ⟨_, inverse⟩ := to_true (by assumption)
    classes at inverse
    have same : x = z := by assumption
    rw [← same] at right
    have opposite := opposite_ordinates left right unit (IsUnit.of_mul_eq_one _ inverse)
    exact absurd ((eq_negation modulus member_u member_v).mpr opposite) (by assumption)
  case «add.entry.pre.reciprocal.2.3» =>
    refine nonzero_of_class (by members) fun zero => ?_
    classes at zero
    have ordinate := zero_ordinate (two_unit (g := g) odd) unit zero
    have same : u = v := by assumption
    refine absurd ((eq_negation modulus member_u member_v).mpr ?_) (by assumption)
    rw [← same, ordinate, neg_zero]
  case «add.entry.pre.reciprocal.3.3» =>
    refine nonzero_of_class (by members) fun zero => ?_
    classes at zero
    exact absurd (cls_injective modulus member_x member_z (sub_eq_zero.mp zero).symm) (by assumption)
  case «add.entry.post.3.1» =>
    have abscissae : x = z := by assumption
    subst abscissae
    have ordinates : u = v := by assumption
    subst ordinates
    have left := point_equation modulus member_a member_b member_cubic pre₂
    obtain ⟨member_i, inverse⟩ := to_true (by assumption)
    classes at inverse
    with_reducible
      refine fun _ => ⟨?_, fun wrong => absurd trivial wrong, fun _ => ⟨fun wrong => absurd trivial wrong, fun _ =>
        Or.inr ⟨Or.inr ⟨negation_defined modulus member_u, by assumption⟩, fun _ => ⟨trivial, rfl, ?_⟩,
          fun wrong => absurd rfl wrong⟩⟩⟩
    · with_reducible
        refine point_of modulus member_a member_b member_cubic ?_ ?_ true (fun _ => ?_)
      · members
      · members
      · classes
        linear_combination tangent_point left inverse
    · with_reducible
        refine tangent_of modulus member_a member_cubic member_x member_u ?_ ?_
          (IsUnit.of_mul_eq_one _ inverse) ?_ ?_
      · members
      · members
      · classes
        linear_combination tangent_abscissa (cls q g a) (cls q g x) inverse
      · classes
        linear_combination tangent_ordinate (cls q g a) (cls q g x) inverse
  case «add.entry.post.5.1» =>
    have left := point_equation modulus member_a member_b member_cubic pre₂
    have right := point_equation modulus member_a member_b member_cubic pre₃
    obtain ⟨member_i, inverse⟩ := to_true (by assumption)
    classes at inverse
    with_reducible
      refine fun _ => ⟨?_, fun wrong => absurd trivial wrong, fun _ => ⟨fun wrong => absurd trivial wrong, fun _ =>
        Or.inr ⟨Or.inl (by assumption), fun same => absurd same (by assumption), fun _ => ⟨trivial, ?_⟩⟩⟩⟩
    · with_reducible
        refine point_of modulus member_a member_b member_cubic ?_ ?_ true (fun _ => ?_)
      · members
      · members
      · classes
        linear_combination chord_point left right inverse
    · with_reducible
        refine chord_of modulus member_cubic member_x member_u member_z member_v ?_ ?_
          (IsUnit.of_mul_eq_one _ inverse) ?_ ?_
      · members
      · members
      · classes
        linear_combination chord_abscissa (cls q g cubic) (cls q g u) (cls q g v) inverse
      · classes
        linear_combination chord_ordinate (cls q g cubic) (cls q g u) (cls q g v) inverse
  case «add.entry.post.2.3» =>
    intro _
    unfold Refused
    intro q' F' R' g' _ shape _
    exact ⟨rfl, Or.inl ⟨by assumption, by assumption, by assumption⟩⟩
  case «add.entry.post.4.3» =>
    intro _
    unfold Refused
    intro q' F' R' g' _ shape _
    obtain ⟨rfl, rfl, rfl, rfl⟩ : q = q' ∧ F = F' ∧ R = R' ∧ g = g' := by simpa using shape
    have refused := to_refused (Bool.eq_false_iff.mpr (by assumption))
    classes at refused
    exact ⟨rfl, Or.inr (Or.inl ⟨by assumption, refused⟩)⟩
  case «add.entry.post.6.3» =>
    intro _
    unfold Refused
    intro q' F' R' g' _ shape _
    obtain ⟨rfl, rfl, rfl, rfl⟩ : q = q' ∧ F = F' ∧ R = R' ∧ g = g' := by simpa using shape
    have refused := to_refused (Bool.eq_false_iff.mpr (by assumption))
    classes at refused
    exact ⟨rfl, Or.inr (Or.inr ⟨by assumption, refused⟩)⟩
  case «add.entry.post.7.1» =>
    exact fun _ => ⟨pre₂, fun wrong => absurd trivial wrong, fun _ =>
      ⟨fun _ => ⟨trivial, trivial, trivial⟩, fun wrong => absurd wrong (by assumption)⟩⟩
  case «add.entry.post.8.1» =>
    have flag : decide (finite' = true) = finite' := by simp
    rw [flag]
    exact fun _ => ⟨pre₃, fun _ => ⟨rfl, trivial, trivial⟩, fun wrong => absurd wrong (by assumption)⟩

theorem halve {n : Int} (range : IntTy.i64.InRange n) (nonnegative : 0 ≤ n) :
    IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.ashr n (IntTy.u64.wrap 1)) = n / 2 := by
  have one : IntTy.u64.wrap 1 = 1 := by decide
  have result : BitOp.apply IntTy.i64 BitOp.ashr n 1 = n / 2 := by
    simp only [BitOp.apply]
    rw [ite_eq_left (by decide)]
    rfl
  rw [one, result]
  exact IntTy.wrap_eq_self ⟨le_trans (by decide) (Int.ediv_nonneg nonnegative (by decide)),
    le_trans (Int.ediv_le_self 2 nonnegative) range.2⟩

theorem halve_measure {n : Int} (positive : 0 < n) : Measure.Lt [(n / 2).toNat] [n.toNat] :=
  ⟨by change 1 ≤ 8; decide, Or.inl (by lia)⟩

set_option hygiene false in
macro "multiple_setup" : tactic => `(tactic| (
  intro q F R g prime shape K field decidable s
  have held := semantic q F R g prime shape K field decidable s
  obtain ⟨h, a, b, c, _⟩ := algebra
  try dsimp only at *
  subst shape
  obtain ⟨modulus, member_a, member_b, member_c⟩ := algebra_frame rfl pre₁))

set_option maxHeartbeats 8000000 in
theorem multiple.proof : multiple.Obligations := by
  vjl_auto2
  all_goals
    try dsimp only at *
    simp only [Obl, Bool.decide_eq_true] at *
  all_goals try rw [halve n_2_range nonnegative]
  all_goals try (first
    | with_reducible exact ⟨pre₃.1, pre₃.2.1, Or.inl Bool.false_ne_true⟩
    | with_reducible exact fun _ => add_post₂ (by assumption)
    | exact Int.ediv_nonneg nonnegative (by decide)
    | exact halve_measure (by assumption))
  case «multiple.entry.inv.loop1.semantic» =>
    intro q F R g prime shape K _ _ s
    simp only [Specialization.point, image_false, zero_add]
  case «multiple.loop1.inv.loop1.semantic» =>
    multiple_setup
    have first := s.sum modulus member_a member_b member_c total doubled (add_post₁_1 (by assumption)).1
      (add_post₁_1 (by assumption)).2
    have second := s.sum modulus member_a member_b member_c doubled doubled (add_post₁ (by assumption)).1
      (Sum.of_double (add_post₁ (by assumption)).2)
    rw [first, second]
    exact step_odd (by assumption) (by assumption) held
  case «multiple.loop1.inv.loop1.2.semantic» =>
    have stop : ¬0 < n_2 / 2 := by rwa [← halve n_2_range nonnegative]
    multiple_setup
    have first := s.sum modulus member_a member_b member_c total doubled (add_post₁ (by assumption)).1
      (add_post₁ (by assumption)).2
    rw [first]
    exact step_last (by assumption) stop held
  case «multiple.loop1.inv.loop1.3.semantic» =>
    have even : n_2.tmod 2 = 0 := Classical.not_not.mp (by assumption)
    multiple_setup
    have second := s.sum modulus member_a member_b member_c doubled doubled (add_post₁ (by assumption)).1
      (Sum.of_double (add_post₁ (by assumption)).2)
    rw [second]
    exact step_even (by assumption) even held
  case «multiple.loop1.inv.loop1.4.semantic» =>
    have stop : ¬0 < n_2 / 2 := by rwa [← halve n_2_range nonnegative]
    exact (step_none (m := n_2) (by assumption) (Classical.not_not.mp (by assumption)) stop).elim
  case «multiple.loop1.post(true,_,_,_,_).3».«multiple.loop1.post.4.3» =>
    intro _
    multiple_setup
    have zero : n_2.toNat = 0 := by lia
    rw [zero, zero_nsmul, add_zero] at held
    rw [Int.toNat_zero, zero_nsmul, add_zero]
    exact held

theorem add.Defined.proof : add.Defined :=
  fun _ _ _ _ _ _ _ => ⟨curve_algebra_defined _ _ _ _, fun holds =>
    ⟨curve_point_defined holds .., fun _ => curve_point_defined holds ..⟩⟩

theorem multiple.Defined.proof : multiple.Defined :=
  fun _ _ _ _ _ _ _ => ⟨curve_algebra_defined _ _ _ _, fun holds _ => curve_point_defined holds ..⟩

theorem add.Satisfiable.proof : add.Satisfiable := by
  refine ⟨_, [], ([3, 0, 0, 0, 1], [3, 0, 0, 2, 0, 1], [3, 0, 0, 2, 0, 1], [3, 0, 0, 2, 0, 1, 1]),
    (false, [3, 0, 0, 2, 0, 1], [3, 0, 0, 2, 0, 1]), (false, [3, 0, 0, 2, 0, 1], [3, 0, 0, 2, 0, 1]), rfl, ?_⟩
  refine ⟨?_, ?_, ?_, witness_algebra, witness_point, witness_point⟩ <;>
    repeat' (first | trivial | (intro _ _; trivial) | constructor)

theorem multiple.Satisfiable.proof : multiple.Satisfiable := by
  refine ⟨_, [], ([3, 0, 0, 0, 1], [3, 0, 0, 2, 0, 1], [3, 0, 0, 2, 0, 1], [3, 0, 0, 2, 0, 1, 1]), 0,
    (false, [3, 0, 0, 2, 0, 1], [3, 0, 0, 2, 0, 1]), rfl, ?_⟩
  refine ⟨?_, ?_, ?_, witness_algebra, le_rfl, witness_point⟩ <;>
    repeat' (first | trivial | (intro _ _; trivial) | constructor)

end Schoof
