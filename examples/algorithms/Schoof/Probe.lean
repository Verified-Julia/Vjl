/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Program

open Schoof.Specs renaming cardinality → specCardinality
open Schoof.Specs renaming curve_algebra → specCurveAlgebra
open Schoof.Specs renaming curve_point → specCurvePoint
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial
namespace Schoof

section Probing

variable {p a b ell k : Int} {probe : ProbeValue}

theorem Probing.bound (probing : Probing p a b ell probe k) :
    0 ≤ k ∧ k ≤ (p + 1 - specCardinality p a b) % ell := by
  obtain ⟨q, n, m, F, R, g, x, u, _, _, -, -, -, -, -, -, -, nonnegative, -, bound, -⟩ := probing
  exact ⟨nonnegative, bound⟩

theorem Probing.target_iff (probing : Probing p a b ell probe k) :
    (probe.2.2.2.1.1 = probe.2.2.1.1 ∧ (probe.2.2.2.1.1 = true →
      probe.2.2.2.1.2.1 = probe.2.2.1.2.1 ∧ probe.2.2.2.1.2.2.1 = probe.2.2.1.2.2.1)) ↔
      k = (p + 1 - specCardinality p a b) % ell := by
  obtain ⟨q, n, m, F, R, g, x, u, _, _, rfl, rfl, half, -, -, -, search, nonnegative, reached, bound, trace⟩ :=
    probing
  rw [search.hit_iff reached half, trace, Int.toNat_of_nonneg nonnegative]
  have positive : (0 : ℤ) < n := by exact_mod_cast search.prime.pos
  have below := Int.emod_lt_of_pos ((q : ℤ) + 1 - specCardinality q a b) positive
  rw [Int.emod_eq_of_lt nonnegative (by lia)]

theorem Probing.same_ring (probing : Probing p a b ell probe k) :
    Specs.same_residue_ring probe.2.2.2.1.2.1 probe.2.2.1.2.1 ∧
      Specs.same_residue_ring probe.2.2.2.1.2.2.1 probe.2.2.1.2.2.1 := by
  obtain ⟨q, n, m, F, R, g, x, u, _, _, -, -, -, -, -, -, search, -, reached, -, -⟩ := probing
  have modulus := search.modulus
  exact ⟨same_of_members modulus (member_of_coordinate modulus reached.point.1)
      (member_of_coordinate modulus search.target.1),
    same_of_members modulus (member_of_coordinate modulus reached.point.2.1)
      (member_of_coordinate modulus search.target.2.1)⟩

theorem Probing.eta (probing : Probing p a b ell probe k) :
    Probing p a b ell (probe.1, (decide (probe.2.1.1 = true), probe.2.1.2),
      (decide (probe.2.2.1.1 = true), probe.2.2.1.2), (decide (probe.2.2.2.1.1 = true), probe.2.2.2.1.2), ()) k := by
  simpa only [Bool.decide_eq_true] using probing

theorem Probing.algebra (probing : Probing p a b ell probe k) :
    specCurveAlgebra probe.1.1 probe.1.2.1 probe.1.2.2.1 probe.1.2.2.2.1 := by
  obtain ⟨q, n, m, F, R, g, x, u, _, _, -, -, -, -, -, algebra, -⟩ := probing
  exact algebra

theorem Probing.current (probing : Probing p a b ell probe k) :
    specCurvePoint probe.1.1 probe.1.2.1 probe.1.2.2.1 probe.1.2.2.2.1 probe.2.2.2.1.1 probe.2.2.2.1.2.1
      probe.2.2.2.1.2.2.1 := by
  obtain ⟨q, n, m, F, R, g, x, u, _, _, -, -, -, shape, -, -, -, -, reached, -, -⟩ := probing
  rw [shape]
  exact reached.point

theorem Probing.frobenius (probing : Probing p a b ell probe k) :
    probe.2.1.1 = true ∧ specCurvePoint probe.1.1 probe.1.2.1 probe.1.2.2.1 probe.1.2.2.2.1 probe.2.1.1
      probe.2.1.2.1 probe.2.1.2.2.1 := by
  obtain ⟨q, n, m, F, R, g, x, u, _, _, -, -, -, shape, finite, -, search, -, -, -, -⟩ := probing
  rw [shape, finite]
  exact ⟨rfl, search.frobenius⟩

theorem Probing.accepted (probing : Probing p a b ell probe k) :
    ¬Refused probe.1 (probe.2.2.2.1.1, probe.2.2.2.1.2) (probe.2.1.1, probe.2.1.2) := by
  obtain ⟨q, n, m, F, R, g, x, u, _, _, -, -, half, shape, -, -, search, -, reached, -, -⟩ := probing
  intro refused
  have modulus := search.modulus
  obtain ⟨finite, cases⟩ := refused q F R g inferInstance shape modulus
  dsimp only at finite cases
  rw [finite] at reached
  have regular := search.regular (by lia) reached
  have member_x := member_of_coordinate modulus reached.point.1
  have member_u := member_of_coordinate modulus reached.point.2.1
  have member_z := member_of_coordinate modulus search.frobenius.1
  have member_v := member_of_coordinate modulus search.frobenius.2.1
  rcases cases with ⟨same, different, opposite⟩ | ⟨same, singular⟩ | ⟨different, singular⟩
  · rcases regular.2.1 (by rw [same]) with equal | negative
    · exact different (cls_injective modulus member_u member_v equal)
    · exact opposite ((eq_negation modulus member_u member_v).mpr negative)
  · exact singular regular.2.2
  · rcases regular.1 with zero | unit
    · exact different (cls_injective modulus member_x member_z (sub_eq_zero.mp zero))
    · exact singular (by rw [← neg_sub]; exact unit.neg)

omit probe in
theorem successor (nonnegative : 0 ≤ k) : (k + 1).toNat = k.toNat + 1 := by
  lia

theorem Probing.step (probing : Probing p a b ell probe k)
    (below : k < (p + 1 - specCardinality p a b) % ell) {result : Bool} {x' u' : List Int}
    (value : specCurvePoint probe.1.1 probe.1.2.1 probe.1.2.2.1 probe.1.2.2.2.1 result x' u')
    (cases : Sum probe.1.2.1 probe.1.2.2.2.1 probe.2.2.2.1.1 probe.2.2.2.1.2.1 probe.2.2.2.1.2.2.1 true
      probe.2.1.2.1 probe.2.1.2.2.1 result x' u') :
    Probing p a b ell (probe.1, probe.2.1, probe.2.2.1, (result, x', u', ()), ()) (k + 1) := by
  obtain ⟨q, n, m, F, R, g, x, u, _, _, rfl, rfl, half, shape, finite, algebra, search, nonnegative, reached, -,
    trace⟩ := probing
  refine ⟨q, n, m, F, R, g, x, u, inferInstance, inferInstance, rfl, rfl, half, shape, finite, algebra, search,
    Int.le_add_one nonnegative, ?_, Int.add_one_le_of_lt below, trace⟩
  rw [successor nonnegative]
  rw [shape] at value
  exact reached.step search.modulus search.member_a search.member_b search.member_c search.frobenius value cases

theorem Probing.below (probing : Probing p a b ell probe k) {found : Bool}
    (hit : found = true ↔ probe.2.2.2.1.1 = probe.2.2.1.1 ∧ (probe.2.2.2.1.1 = true →
      probe.2.2.2.1.2.1 = probe.2.2.1.2.1 ∧ probe.2.2.2.1.2.2.1 = probe.2.2.1.2.2.1))
    (miss : ¬found = true) : k < (p + 1 - specCardinality p a b) % ell := by
  rw [probing.target_iff] at hit
  have bound := probing.bound
  have different : k ≠ (p + 1 - specCardinality p a b) % ell := fun same => miss (hit.mpr same)
  lia

theorem traceBound_spec (known : Probing p a b ell probe 0) :
    ∃ t : Int × Int × Int × Int, Probing t.1 t.2.1 t.2.2.1 t.2.2.2 probe 0 ∧
      traceBound probe = (t.1 + 1 - specCardinality t.1 t.2.1 t.2.2.1) % t.2.2.2 := by
  have known : ∃ t : Int × Int × Int × Int, Probing t.1 t.2.1 t.2.2.1 t.2.2.2 probe 0 := ⟨(p, a, b, ell), known⟩
  unfold traceBound
  rw [dite_eq_left_of_eq_true (eq_true known)]
  exact ⟨known.choose, known.choose_spec, rfl⟩

theorem step_measure {bound candidate : Int} (below : candidate < bound) :
    Measure.Lt [(bound - (candidate + 1)).toNat] [(bound - candidate).toNat] :=
  ⟨by change 1 ≤ 8; decide, Or.inl (by lia)⟩

end Probing

set_option maxHeartbeats 4000000 in
theorem at_target.proof : at_target.Obligations := by
  vjl_auto2
  case «at_target.entry.pre.lib_op_eq__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem» => exact pre.same_ring.1
  case «at_target.entry.pre.lib_op_eq__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem.2» => exact pre.same_ring.2
  all_goals
    intro _ _ _ _ _ _
    subst_vars
    simp_all

set_option maxHeartbeats 4000000 in
theorem advance.proof : advance.Obligations := by
  vjl_auto2
  case «advance.entry.pre.add.1» => exact pre₁.algebra
  case «advance.entry.pre.add.2» => simpa only [Bool.decide_eq_true] using pre₁.current
  case «advance.entry.pre.add.3» => simpa only [Bool.decide_eq_true] using pre₁.frobenius.2
  case «advance.entry.cond» =>
    by_contra refused
    exact pre₁.accepted (by simpa only [Bool.decide_eq_true] using add_post₃ refused)
  case «advance.entry.post» =>
    intro p' a' b' ell' k' ⟨probing, below⟩
    have sum := add_post₁ (by assumption)
    simp only [Bool.decide_eq_true] at sum ⊢
    rw [probing.frobenius.1] at sum
    exact probing.step below sum.1 sum.2

set_option maxHeartbeats 4000000 in
theorem trace_residue.proof : trace_residue.Obligations := by
  vjl_auto2
  case «trace_residue.loop1.pre.at_target» => exact ⟨p, a, b, ell, candidate, (inv p a b ell pre).eta⟩
  case «trace_residue.loop1.pre.advance» =>
    have probing := inv p a b ell pre
    have hit := at_target_post p a b ell candidate probing.eta
    simp only [Bool.decide_eq_true] at hit
    exact ⟨p, a, b, ell, candidate, probing.eta, probing.below hit (by simp_all)⟩
  case «trace_residue.loop1.inv.loop1» =>
    intro p' a' b' ell' start
    have probing := inv p' a' b' ell' start
    have hit := at_target_post p' a' b' ell' candidate probing.eta
    simp only [Bool.decide_eq_true] at hit
    exact advance_post p' a' b' ell' candidate ⟨probing.eta, probing.below hit (by simp_all)⟩
  case «trace_residue.loop1.measure.loop1» =>
    obtain ⟨t, start, value⟩ := traceBound_spec pre
    have probing := inv t.1 t.2.1 t.2.2.1 t.2.2.2 start
    have hit := at_target_post t.1 t.2.1 t.2.2.1 t.2.2.2 candidate probing.eta
    simp only [Bool.decide_eq_true] at hit
    rw [value]
    exact step_measure (probing.below hit (by simp_all))
  case «trace_residue.loop1.post» =>
    intro p' a' b' ell' start
    have probing := inv p' a' b' ell' start
    have hit := at_target_post p' a' b' ell' candidate probing.eta
    simp only [Bool.decide_eq_true] at hit
    exact probing.target_iff.mp (hit.mp (by simp_all))

end Schoof
