/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Stage
import Schoof.Integers

open Schoof.Specs renaming cardinality → specCardinality
open Schoof.Specs renaming curve_input → specCurveInput
open Schoof.Specs renaming zz_prime → specPrime
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial
namespace Schoof

def smallPrimes : Finset ℕ :=
  {3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113}

theorem small_facts : ∀ r ∈ smallPrimes, r.Prime ∧ 3 ≤ r ∧ r ≤ 113 := by
  decide

theorem small_product : ∏ r ∈ smallPrimes, r = 15805027320208803894072603145771831246637343495 := by
  decide

theorem natural_prime {n : Int} (prime : specPrime n) : n.toNat.Prime := by
  have large := prime.1
  have cast : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg (by lia)
  refine prime_of_trial_division (by lia) fun d member => ?_
  rw [cast] at member ⊢
  exact prime.2 d member

theorem candidate_below {p modulus ell : Int} (range : p ≤ IntTy.i64.max) (large : 5 ≤ p) (positive : 1 ≤ modulus)
    (bound : modulus ≤ p * p + 1) (candidate : Candidate p modulus ell)
    (blocked : ell = p ∨ modulus.fmod ell = 0) : ell < 113 := by
  by_contra full
  have top : ell = 113 := by have := candidate.high; lia
  subst top
  have divides : ∀ r ∈ smallPrimes.erase p.toNat, r ∣ modulus.toNat := by
    intro r member
    obtain ⟨different, member⟩ := Finset.mem_erase.mp member
    have facts := small_facts r member
    have cases : (r : Int) = p ∨ (r : Int) ∣ modulus := by
      by_cases last : r = 113
      · subst last
        rcases blocked with same | zero
        · exact Or.inl same
        · rw [Int.fmod_eq_emod_of_nonneg _ (by decide)] at zero
          exact Or.inr (Int.dvd_of_emod_eq_zero zero)
      · exact candidate.earlier r facts.1 facts.2.1 (by lia)
    rcases cases with same | dvd
    · exact absurd (by lia) different
    · exact Int.natCast_dvd_natCast.mp (by rwa [Int.toNat_of_nonneg (by lia)])
  have product := Finset.prod_primes_dvd modulus.toNat
    (fun r member => (small_facts r (Finset.mem_of_mem_erase member)).1.prime) divides
  have size := Nat.le_of_dvd (by lia) product
  have total : ∏ r ∈ smallPrimes, r ≤ (∏ r ∈ smallPrimes.erase p.toNat, r) * 113 := by
    by_cases member : p.toNat ∈ smallPrimes
    · rw [← Finset.mul_prod_erase smallPrimes (fun r => r) member, mul_comm]
      exact Nat.mul_le_mul_left _ (small_facts _ member).2.2
    · rw [Finset.erase_eq_of_notMem member]
      lia
  rw [small_product] at total
  have limit : IntTy.i64.max = 9223372036854775807 := rfl
  have square : p * p ≤ 9223372036854775807 * 9223372036854775807 := by nlinarith
  lia

theorem candidate_next {p modulus ell next : Int} (candidate : Candidate p modulus ell) (below : ell < 113)
    (blocked : ell = p ∨ modulus.fmod ell = 0) (larger : next > ell) (prime : specPrime next)
    (least : ∀ r ∈ irange (ell + 1) (next - 1), ¬specPrime r) : Candidate p modulus next := by
  have low := candidate.low
  have top : specPrime ((113 : ℕ) : Int) := prime_of_nat (small_facts 113 (by decide)).1
  refine ⟨natural_prime prime, by lia, ?_, fun r natural three smaller => ?_⟩
  · by_contra beyond
    exact least 113 (mem_irange.mpr ⟨by lia, by lia⟩) top
  · by_cases before : (r : Int) < ell
    · exact candidate.earlier r natural three before
    · by_cases same : (r : Int) = ell
      · rcases blocked with equal | zero
        · exact Or.inl (same.trans equal)
        · rw [Int.fmod_eq_emod_of_nonneg _ (by lia)] at zero
          exact Or.inr (same ▸ Int.dvd_of_emod_eq_zero zero)
      · exact absurd (prime_of_nat natural) (least r (mem_irange.mpr ⟨by lia, by lia⟩))

theorem candidate_measure {ell next : Int} (larger : next > ell) (high : next ≤ 113) :
    Measure.Lt [1, (113 - next).toNat] [1, (113 - ell).toNat] :=
  Measure.lt_of_lt_after [1] (by lia)

theorem fmod_small {a q : Int} (low : 0 ≤ a) (high : a < q) : a.fmod q = a := by
  rw [Int.fmod_eq_emod_of_nonneg _ (by lia), Int.emod_eq_of_lt low high]

open Lean Elab Tactic Meta in
elab "split_tuples" : tactic => do
  let rec loop : Nat → TacticM Unit
    | 0 => pure ()
    | fuel + 1 => do
      let goal ← getMainGoal
      let found ← goal.withContext do
        (← getLCtx).findDeclM? fun declaration => do
          if declaration.isImplementationDetail then
            return none
          let type ← withReducible (whnf (← instantiateMVars declaration.type))
          if type.isAppOf ``Prod then
            return some declaration.fvarId
          else
            return none
      match found with
      | none => pure ()
      | some target =>
        let subgoals ← goal.cases target
        replaceMainGoal (subgoals.toList.map (·.mvarId))
        loop fuel
  loop 64

open Lean Elab Tactic Meta in
def recallHypothesis (test : Expr → Bool) (name : Name) : TacticM Unit := do
  let goal ← getMainGoal
  goal.withContext do
    let found ← (← getLCtx).findDeclRevM? fun declaration => do
      if declaration.isImplementationDetail then
        return none
      let type ← instantiateMVars declaration.type
      if test type then
        return some declaration
      else
        return none
    match found with
    | none => throwError "no matching hypothesis"
    | some declaration =>
      let goal ← goal.assert name declaration.type declaration.toExpr
      let (_, goal) ← goal.intro1P
      replaceMainGoal [goal]

open Lean Elab Tactic Meta in
elab "recall_head " c:ident " as " h:ident : tactic => do
  let constant ← realizeGlobalConstNoOverloadWithInfo c
  recallHypothesis (·.isAppOf constant) h.getId

open Lean Elab Tactic Meta in
elab "recall_with " c:ident " as " h:ident : tactic => do
  let constant ← realizeGlobalConstNoOverloadWithInfo c
  recallHypothesis (fun type => (type.find? (·.isConstOf constant)).isSome) h.getId

open Lean Elab Tactic Meta in
elab "clear_side" : tactic => do
  let goal ← getMainGoal
  let targets ← goal.withContext do
    let mut targets := #[]
    for declaration in ← getLCtx do
      if declaration.isImplementationDetail then
        continue
      let type ← instantiateMVars declaration.type
      match type.getAppFn with
      | .const name _ =>
        if name == ``Vjl.IntTy.InRange || name.components.getLast? == some `ok then
          targets := targets.push declaration.fvarId
      | _ => pure ()
    return targets
  let mut current := goal
  for target in targets.reverse do
    current ← current.tryClear target
  replaceMainGoal [current]

theorem short_coefficients {x y z : Int} {c : List Int} (short : (x :: y :: z :: c).length ≤ 20000) :
    c.length ≤ 20000 := by
  simp only [List.length_cons] at short
  lia

theorem factor_short {x y z : Int} {c f : List Int} (short : (x :: y :: z :: c).length ≤ 20000)
    (shorter : f.length < 3 + c.length) : f.length ≤ 20000 := by
  simp only [List.length_cons] at short
  lia

theorem factor_shorter {x y z : Int} {c f : List Int} (shorter : f.length < 3 + c.length) :
    f.length < (x :: y :: z :: c).length := by
  simp only [List.length_cons]
  lia

theorem factor_measure {x y z : Int} {c f : List Int} (shorter : f.length < 3 + c.length) :
    Measure.Lt [0, f.length] [0, (x :: y :: z :: c).length] :=
  Measure.lt_of_lt_after [0] (factor_shorter shorter)

theorem pair_first {α : Type} [Inhabited α] (x y : α) : [x, y]⟦1⟧ = x :=
  rfl

theorem pair_second {α : Type} [Inhabited α] (x y : α) : [x, y]⟦2⟧ = y :=
  rfl

theorem field_pair (q F a b : Int) (first : 0 ≤ a ∧ a < q) (second : 0 ≤ b ∧ b < q) :
    ∀ k ∈ irange 1 2, [(q, F, a), (q, F, b)]⟦k⟧.1 = q ∧ [(q, F, a), (q, F, b)]⟦k⟧.2.1 = F ∧
      0 ≤ [(q, F, a), (q, F, b)]⟦k⟧.2.2 ∧ [(q, F, a), (q, F, b)]⟦k⟧.2.2 < q := by
  intro k member
  obtain ⟨lower, upper⟩ := mem_irange.mp member
  obtain rfl | rfl : k = 1 ∨ k = 2 := by lia
  · exact ⟨rfl, rfl, first⟩
  · exact ⟨rfl, rfl, second⟩

theorem discriminant_nonzero {q : ℕ} (prime : q.Prime) (large : (5 : Int) ≤ q) {a b : Int}
    (nonzero : (4 * a * a * a + 27 * b * b).fmod q ≠ 0) : (16 * (4 * a ^ 3 + 27 * b ^ 2)).fmod q ≠ 0 := by
  intro zero
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg q)] at zero nonzero
  have integer := Nat.prime_iff_prime_int.mp prime
  rcases integer.dvd_or_dvd (Int.dvd_of_emod_eq_zero zero) with sixteen | discriminant
  · have power : (q : Int) ∣ 2 ^ 4 := sixteen
    have two := Int.le_of_dvd (by decide) (integer.dvd_of_dvd_pow power)
    lia
  · apply nonzero
    rw [show 4 * a * a * a + 27 * b * b = 4 * a ^ 3 + 27 * b ^ 2 by ring]
    exact Int.emod_eq_zero_of_dvd discriminant

theorem initial_short {x y z : Int} {c : List Int} (short : c.length ≤ 19000) :
    (x :: y :: z :: c).length ≤ 20000 := by
  simp only [List.length_cons]
  lia

theorem index_second (x y z : Int) (d : List Int) :
    ((1 : Int) ≤ 2 ∧ (2 : Int) ≤ ((x :: y :: z :: d).length : Int)) ∧ y = (x :: y :: z :: d)⟦2⟧ := by
  refine ⟨⟨by decide, ?_⟩, (idx_second _ _ _).symm⟩
  simp only [List.length_cons]
  lia

theorem Setting.residue_nonneg {q n : ℕ} {c : List Int} {a b : Int} (setting : Setting q c a b n) :
    (q : Int).fmod n ≥ 0 := by
  rw [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg n)]
  exact Int.emod_nonneg _ setting.nonzero

theorem inverse_exists {modulus : Int} {n : ℕ} (prime : n.Prime) (coprime : ¬modulus.fmod n = 0) :
    ∃ r ∈ irange 0 ((n : Int) - 1), (modulus * r).fmod n = 1 := by
  have fact : Fact n.Prime := ⟨prime⟩
  have two := prime.two_le
  simp only [Int.fmod_eq_emod_of_nonneg _ (Int.natCast_nonneg n)] at coprime ⊢
  have unit : ((modulus : Int) : ZMod n) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact fun divides => coprime (Int.emod_eq_zero_of_dvd divides)
  have below := ZMod.val_lt (modulus : ZMod n)⁻¹
  refine ⟨((modulus : ZMod n)⁻¹).val, mem_irange.mpr ⟨by lia, by lia⟩, ?_⟩
  have equal : ((modulus * (((modulus : ZMod n)⁻¹).val : Int) : Int) : ZMod n) = ((1 : Int) : ZMod n) := by
    push_cast
    rw [ZMod.natCast_zmod_val, mul_inv_cancel₀ unit]
  have congruent := (ZMod.intCast_eq_intCast_iff _ _ _).mp equal
  rwa [Int.ModEq, Int.emod_eq_of_lt (a := 1) (by decide) (by lia)] at congruent

set_option hygiene false in
macro "normal" : tactic => `(tactic|
  simp only [Int.toNat_natCast, in_ring_cons, coefficients_cons, idx_head, fmod_small pre₁.2.1.1 pre₁.2.1.2,
    fmod_small pre₁.2.2.1.1 pre₁.2.2.1.2, power_fold, product_fold, generator_fold, constant_fold, unit_fold,
    cubic_fold, Bool.decide_eq_true, true_implies, not_true_eq_false, false_implies, not_false_eq_true,
    Bool.not_eq_true, Bool.false_eq_true, Bool.not_eq_false, Obl] at *)

set_option hygiene false in
macro "loop_setup" : tactic => `(tactic| (
  have large := pre₁.1.1
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q := ⟨p.toNat, (Int.toNat_of_nonneg (le_trans (by decide) large)).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, ell = n := ⟨ell.toNat, (Int.toNat_of_nonneg (le_trans (by decide) low)).symm⟩
  clear_side
  generalize Specs.coefficients h = c at *
  split_tuples
  try dsimp only at *
  try simp only [Prod.mk.injEq] at *
  try normal
  try casesm* _ = _ ∧ _
  try subst_vars
  try normal
  try casesm* _ = _ ∧ _
  try subst_vars
  try normal))

set_option hygiene false in
macro "entry_setup" : tactic => `(tactic| (
  have large := pre₁.1.1
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, p = q := ⟨p.toNat, (Int.toNat_of_nonneg (le_trans (by decide) large)).symm⟩
  obtain ⟨n, rfl⟩ : ∃ n : ℕ, ell = n := ⟨ell.toNat, (Int.toNat_of_nonneg (le_trans (by decide) low)).symm⟩
  clear_side
  split_tuples
  try dsimp only at *
  try simp only [Prod.mk.injEq, List.map_cons, List.map_nil, pair_first, pair_second] at *
  try normal
  try casesm* _ = _ ∧ _
  try subst_vars
  try normal
  try casesm* _ = _ ∧ _
  try subst_vars
  try normal))

set_option hygiene false in
macro "round" : tactic => `(tactic| (
  have setting : Setting q c a b n := ⟨pre₁, ⟨reduced, trimmed⟩, long, short_coefficients short, prime,
    by exact_mod_cast low, by exact_mod_cast distinct, divides⟩
  have fact := setting.fact
  have large2 : (2 : Int) ≤ q := le_trans (by decide) large
  obtain ⟨m, half⟩ := setting.half))

set_option hygiene false in
macro "canon" : tactic => `(tactic| first
  | exact x_canonical large2
  | exact add_canonical q _ _
  | exact scale_canonical q _ _
  | exact pow_canonical q _ _
  | exact monic_canonical q setting.canonical
  | exact setting.canonical)

set_option hygiene false in
macro "member0" : tactic => `(tactic| first
  | exact (setting.generator _ _).1
  | exact (setting.cubic _ _).1
  | exact (setting.constant _ _ _).1
  | exact (setting.unit _ _).1)

set_option hygiene false in
macro "member1" : tactic => `(tactic| first
  | member0
  | exact (residue_power (setting.modulus _ _) (by member0) _).1)

set_option hygiene false in
macro "member2" : tactic => `(tactic| first
  | member1
  | exact (residue_power (setting.modulus _ _) (by member1) _).1)

set_option hygiene false in
macro "member" : tactic => `(tactic| first
  | member2
  | exact (product_member (setting.modulus _ _) (by member2) (by member2)).1)

theorem length_bounds (x y z : Int) {c : List Int} (long : 2 ≤ c.length) (short : c.length ≤ 20000) :
    (5 : Int) ≤ ((x :: y :: z :: c).length : Int) ∧ ((x :: y :: z :: c).length : Int) ≤ IntTy.i64.max.tdiv 2 := by
  have limit : IntTy.i64.max.tdiv 2 = 4611686018427387903 := by decide
  simp only [List.length_cons]
  lia

theorem length_index (x y z : Int) (c : List Int) {k : Int} (low : 1 ≤ k) (high : k ≤ 3) :
    1 ≤ k ∧ k ≤ ((x :: y :: z :: c).length : Int) := by
  simp only [List.length_cons]
  lia

set_option hygiene false in
macro "stage" : tactic => `(tactic| (loop_setup <;> round))

set_option hygiene false in
macro "candidate_step" side:term : tactic => `(tactic| (
  have current : Candidate p modulus ell := ⟨prime, low, high, earlier⟩
  have blocked : ell = p ∨ modulus.fmod ell = 0 := $side (by assumption)
  have below := candidate_below p_range.2 pre₁.1.1 pre₂ pre₃ current blocked
  subst lib_ZZRingElem__i64_post
  try subst lib_i64__ZZRingElem_post
  have next := candidate_next current below blocked lib_Nemo_next_prime__ZZRingElem_post₁ lib_Nemo_next_prime__ZZRingElem_post₂ lib_Nemo_next_prime__ZZRingElem_post₃))

set_option maxHeartbeats 4000000 in
theorem prepare.proof : prepare.Obligations := by
  vjl_auto2
  case «prepare.entry.inv.loop1.prime» => decide
  case «prepare.loop1.pre.lib_i64__ZZRingElem.2» => candidate_step Or.inl; exact le_trans next.high (by decide)
  case «prepare.loop1.inv.loop1.prime» => candidate_step Or.inl; exact next.prime
  case «prepare.loop1.inv.loop1.high» => candidate_step Or.inl; exact next.high
  case «prepare.loop1.inv.loop1.earlier» => candidate_step Or.inl; exact next.earlier
  case «prepare.loop1.measure.loop1» => candidate_step Or.inl; exact candidate_measure lib_Nemo_next_prime__ZZRingElem_post₁ next.high
  case «prepare.loop1.pre.lib_i64__ZZRingElem.2.2» => candidate_step Or.inr; exact le_trans next.high (by decide)
  case «prepare.loop1.inv.loop1.2.prime» => candidate_step Or.inr; exact next.prime
  case «prepare.loop1.inv.loop1.2.high» => candidate_step Or.inr; exact next.high
  case «prepare.loop1.inv.loop1.2.earlier» => candidate_step Or.inr; exact next.earlier
  case «prepare.loop1.measure.loop1.2» => candidate_step Or.inr; exact candidate_measure lib_Nemo_next_prime__ZZRingElem_post₁ next.high
  case «prepare.loop1.pre.lib_Nemo_GF__i64.2» =>
    entry_setup
    exact pre₁.1.2
  case «prepare.loop1.pre.lib_Hecke_elliptic_curve__FqField__vec_FqFieldElem.3» =>
    entry_setup
    exact field_pair _ _ _ _ pre₁.2.1 pre₁.2.2.1
  case «prepare.loop1.pre.lib_Hecke_elliptic_curve__FqField__vec_FqFieldElem.4» =>
    entry_setup
    exact discriminant_nonzero (by simpa using input_prime pre₁) large pre₁.2.2.2
  case «prepare.loop1.pre.lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.1» =>
    entry_setup
    exact (show (2 : Int) ≤ q from le_trans (by decide) large)
  case «prepare.loop1.pre.lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.2» =>
    entry_setup
    exact pre₁.2.1
  case «prepare.loop1.pre.lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.3» =>
    entry_setup
    exact pre₁.2.2.1
  case «prepare.loop1.pre.lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.5» | «prepare.loop1.pre.lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.6» =>
    entry_setup
    rfl
  case «prepare.loop1.inv.loop2.base» =>
    entry_setup
    exact ⟨trivial, trivial⟩
  case «prepare.loop1.inv.loop2.generator» | «prepare.loop1.inv.loop2.shape» =>
    entry_setup
  case «prepare.loop1.inv.loop2.canonical.reduced» | «prepare.loop1.inv.loop2.canonical.trimmed» |
      «prepare.loop1.inv.loop2.long» | «prepare.loop1.inv.loop2.short» | «prepare.loop1.inv.loop2.divides» =>
    entry_setup
    recall_head Not as distinct
    have start := initial_factor pre₁ prime (by exact_mod_cast low) (by exact_mod_cast high)
      (fun same => distinct (by rw [same]))
    first
      | exact start.1.reduced
      | exact start.1.trimmed
      | exact start.2.1
      | exact initial_short start.2.2.1
      | exact start.2.2.2
  case «prepare.loop2.pre.lib_AbstractAlgebra_residue_ring__FqPolyRing__FqPolyRingElem.1» | «prepare.loop2.pre.lib_op_pow__FqPolyRingElem__i64.1» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.1» |
      «prepare.loop2.pre.lib_op_add__FqPolyRingElem__FqPolyRingElem» | «prepare.loop2.pre.lib_op_add__FqPolyRingElem__FqFieldElem.1» | «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.2» |
      «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.2.2» | «prepare.loop2.pre.lib_op_pow__FqPolyRingElem__i64.2.1» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.2.1» |
      «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.3.2» | «prepare.loop2.pre.lib_op_pow__FqPolyRingElem__i64.3.1» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.3.1» |
      «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.4.2» | «prepare.loop2.pre.lib_op_pow__FqPolyRingElem__i64.4.1» | «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.5.2» =>
    stage
    first
      | exact prime_field_poly_cons large2 _ _ (by canon)
      | exact same_ring_cons large2 _ _ (by canon) (by canon)
  case «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.2» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.3» | «prepare.loop2.pre.lib_op_add__FqPolyRingElem__FqFieldElem.2» |
      «prepare.loop2.pre.lib_op_add__FqPolyRingElem__FqFieldElem.3» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.2.2» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.2.3» |
      «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.3.2» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.3.3» =>
    stage
    first
      | exact ⟨length_index _ _ _ _ (by decide) (by decide), trivial⟩
      | exact index_second _ _ _ _
  case «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.4» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.5» | «prepare.loop2.pre.lib_op_add__FqPolyRingElem__FqFieldElem.4» |
      «prepare.loop2.pre.lib_op_add__FqPolyRingElem__FqFieldElem.5» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.2.4» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.2.5» |
      «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.3.4» | «prepare.loop2.pre.lib_op_mul__FqFieldElem__FqPolyRingElem.3.5» =>
    stage
    first
      | exact pre₁.2.1.1
      | exact pre₁.2.1.2
      | exact pre₁.2.2.1.1
      | exact pre₁.2.2.1.2
  case «prepare.loop2.pre.lib_AbstractAlgebra_residue_ring__FqPolyRing__FqPolyRingElem.2» =>
    stage
    exact length_bounds _ _ _ long setting.short
  case «prepare.loop2.pre.lib_AbstractAlgebra_residue_ring__FqPolyRing__FqPolyRingElem.3» =>
    stage
    exact ⟨trivial, (idx_second _ _ _).symm, rfl⟩
  case «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.1» | «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.2.1» | «prepare.loop2.pre.lib_AbstractAlgebra_modulus__EuclideanRingResidueRing_FqPolyRingElem» |
      «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.3.1» | «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.4.1» | «prepare.loop2.pre.lib_call__EuclideanRingResidueRing_FqPolyRingElem__FqPolyRingElem.5.1» =>
    stage
    exact (setting.modulus _ _).holds
  case «prepare.loop2.pre.lib_op_pow__EuclideanRingResidueRingElem_FqPolyRingElem__i64.1» | «prepare.loop2.pre.lib_op_pow__EuclideanRingResidueRingElem_FqPolyRingElem__i64.2.1» | «prepare.loop2.pre.lib_op_pow__EuclideanRingResidueRingElem_FqPolyRingElem__i64.3.1» |
      «prepare.loop2.pre.lib_op_pow__EuclideanRingResidueRingElem_FqPolyRingElem__i64.4.1» =>
    stage
    exact residue_of_member (setting.modulus _ _) (by member)
  case «prepare.loop2.pre.lib_op_mul__EuclideanRingResidueRingElem_FqPolyRingElem__EuclideanRingResidueRingElem_FqPolyRingElem» =>
    stage
    exact same_of_members (setting.modulus _ _) (by member) (by member)
  case «prepare.loop2.pre.lib_op_pow__FqPolyRingElem__i64.4.3» =>
    stage
    (rw [Int.zero_mul]; decide)
  case «prepare.loop2.pre.multiple.1» | «prepare.loop2.pre.add.1» =>
    stage
    exact setting.algebra _ _
  case «prepare.loop2.pre.multiple.2» =>
    stage
    exact setting.residue_nonneg
  case «prepare.loop2.pre.multiple.3» =>
    stage
    exact (setting.points _ _ half).1
  case «prepare.loop2.pre.add.2» =>
    stage
    exact (setting.points _ _ half).2.2.1
  case «prepare.loop2.pre.add.3» =>
    stage
    recall_head Schoof.Specs.curve_point as known
    exact known
  case «prepare.loop2.pre.lib_invmod__big__big.1» | «prepare.loop2.post(ell,_,res).1» =>
    stage
    exact (show (2 : Int) ≤ n from le_trans (by decide) low)
  case «prepare.loop2.pre.lib_invmod__big__big.2» =>
    stage
    exact inverse_exists prime coprime
  case «prepare.loop2.post(ell,_,res).3» =>
    stage
    recall_head Schoof.Specs.curve_point as multiple
    recall_head Schoof.Multiplied as multiplied
    recall_with Schoof.Specs.tangent as added
    refine setting.prepared _ _ multiple multiplied added.1 ?_
    unfold Sum
    simpa only [Bool.decide_eq_true, true_implies, not_true_eq_false, false_implies, not_false_eq_true,
      Bool.not_eq_true, Bool.false_eq_true, Bool.not_eq_false] using added.2
  case «prepare.loop2.inv.loop2.base» | «prepare.loop2.inv.loop2.shape» |
      «prepare.loop2.inv.loop2.canonical.reduced» | «prepare.loop2.inv.loop2.canonical.trimmed» |
      «prepare.loop2.inv.loop2.long» | «prepare.loop2.inv.loop2.short» | «prepare.loop2.inv.loop2.divides» |
      «prepare.loop2.inv.loop2.2.base» | «prepare.loop2.inv.loop2.2.shape» |
      «prepare.loop2.inv.loop2.2.canonical.reduced» | «prepare.loop2.inv.loop2.2.canonical.trimmed» |
      «prepare.loop2.inv.loop2.2.long» | «prepare.loop2.inv.loop2.2.short» | «prepare.loop2.inv.loop2.2.divides» |
      «prepare.loop2.measure.loop2» | «prepare.loop2.measure.loop2.2» =>
    stage
    recall_head Schoof.Specs.proper_factor as proper
    obtain ⟨shape, canonical, long', shorter, divides'⟩ := setting.factor _ _ proper
    first
      | exact ⟨trivial, trivial⟩
      | exact shape
      | exact canonical.reduced
      | exact canonical.trimmed
      | exact long'
      | exact divides'
      | exact factor_short short shorter
      | exact factor_measure shorter

end Schoof
