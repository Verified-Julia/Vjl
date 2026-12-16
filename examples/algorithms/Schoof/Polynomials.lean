/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Schoof
import NumberTheory.PrimeFieldPolynomials
import NumberTheory.PrimeResidues

open Schoof.Specs renaming trim → specTrim
open Schoof.Specs renaming addmod → specAdd
open Schoof.Specs.addmod renaming ok → specAddDefined
open Schoof.Specs renaming submod → specSub
open Schoof.Specs.submod renaming ok → specSubDefined
open Schoof.Specs renaming scalemod → specScale
open Schoof.Specs.scalemod renaming ok → specScaleDefined
open Schoof.Specs renaming mulmod → specMul
open Schoof.Specs.mulmod renaming ok → specMulDefined
open Schoof.Specs renaming powcoeffs → specPow
open Schoof.Specs.powcoeffs renaming ok → specPowDefined
open Schoof.Specs renaming inverse → specInverse
open Schoof.Specs.division_step renaming vec_big__vec_big__big → specStep
open Schoof.Specs.division_step.vec_big__vec_big__big renaming ok → specStepDefined
open Schoof.Specs renaming division_tail → specTail
open Schoof.Specs.division_tail renaming ok → specTailDefined
open Schoof.Specs renaming polyrem → specRem
open Schoof.Specs.polyrem renaming ok → specRemDefined
open Schoof.Specs renaming powmod → specPowmod
open Schoof.Specs.powmod renaming ok → specPowmodDefined
open Schoof.Specs renaming monic → specMonic
open Schoof.Specs.monic renaming ok → specMonicDefined
open Schoof.Specs renaming polygcd → specGcd
open Schoof.Specs.polygcd renaming ok → specGcdDefined
open Schoof.Specs renaming cubic_roots → specCubicRoots
open Schoof.Specs renaming in_ring → specInRing
open Schoof.Specs renaming coefficients → specCoefficients
open Schoof.Specs renaming canonical → specCanonical
open Vjl Vjl.PrimeFieldPolynomials Vjl.PrimeResidues Polynomial

namespace Schoof

theorem trim_total (p : Nat) (c : List Int) :
    (specTrim c).length ≤ c.length ∧ toPoly p (specTrim c) = toPoly p c ∧
      (∀ x ∈ specTrim c, x ∈ c) ∧ (specTrim c = [] ∨ (specTrim c)⟦((specTrim c).length : Int)⟧ ≠ 0) := by
  by_cases empty : c.length = 0
  · have nil : c = [] := List.length_eq_zero_iff.mp empty
    subst nil
    rw [specTrim]
    simp
  have positive : 1 ≤ (c.length : Int) := by lia
  by_cases trailing : c⟦(c.length : Int)⟧ = 0
  · let init := c.take ((c.length : Int) - 1).toNat
    have shorter : init.length < c.length := by simp [init]; lia
    obtain ⟨length, poly, members, trimmed⟩ := trim_total p init
    have value : specTrim c = specTrim init := by
      rw [specTrim]
      simp [empty, trailing, init, slice_prefix]
    refine ⟨by rw [value]; lia, ?_, ?_, by rw [value]; exact trimmed⟩
    · rw [value, poly]
      ext i
      rw [coeff_toPoly, coeff_toPoly]
      by_cases inside : (i : Int) + 1 ≤ (c.length : Int) - 1
      · rw [PrimeFieldPolynomials.idx_take (by lia) (by lia)]
      · rw [idx_beyond (by simp [init]; lia)]
        by_cases last : (i : Int) + 1 = c.length
        · rw [last, trailing]
        · rw [idx_beyond (by lia)]
    · intro x member
      rw [value] at member
      exact List.mem_of_mem_take (members x member)
  · have value : specTrim c = c := by
      rw [specTrim]
      simp [empty, trailing]
    rw [value]
    exact ⟨le_rfl, rfl, fun _ member => member, Or.inr trailing⟩
termination_by c.length
decreasing_by exact shorter

theorem toPoly_trim (p : Nat) (c : List Int) : toPoly p (specTrim c) = toPoly p c := (trim_total p c).2.1

theorem trim_canonical {p : Nat} {c : List Int} (reduced : ∀ x ∈ c, 0 ≤ x ∧ x < p) :
    Canonical p (specTrim c) :=
  ⟨fun x member => reduced x ((trim_total p c).2.2.1 x member), (trim_total p c).2.2.2⟩

theorem toPoly_add (p : Nat) [NeZero p] (c d : List Int) :
    toPoly p (specAdd c d p) = toPoly p c + toPoly p d := by
  rw [specAdd, toPoly_trim]
  ext i
  rw [coeff_tabulate, coeff_add, coeff_toPoly, coeff_toPoly]
  split
  · rw [cast_fmod, Int.cast_add, idx_guard, idx_guard]
  · rw [idx_beyond (by lia), idx_beyond (by lia)]
    simp

theorem add_canonical (p : Nat) [NeZero p] (c d : List Int) : Canonical p (specAdd c d p) := by
  rw [specAdd]
  exact trim_canonical (reduced_tabulate p _ _)

theorem add_defined (p : Int) (nonzero : p ≠ 0) (c d : List Int) : specAddDefined c d p :=
  fun _ _ => nonzero

theorem toPoly_sub (p : Nat) [NeZero p] (c d : List Int) :
    toPoly p (specSub c d p) = toPoly p c - toPoly p d := by
  rw [specSub, toPoly_trim]
  ext i
  rw [coeff_tabulate, coeff_sub, coeff_toPoly, coeff_toPoly]
  split
  · rw [cast_fmod, Int.cast_sub, idx_guard, idx_guard]
  · rw [idx_beyond (by lia), idx_beyond (by lia)]
    simp

theorem sub_canonical (p : Nat) [NeZero p] (c d : List Int) : Canonical p (specSub c d p) := by
  rw [specSub]
  exact trim_canonical (reduced_tabulate p _ _)

theorem sub_defined (p : Int) (nonzero : p ≠ 0) (c d : List Int) : specSubDefined c d p :=
  fun _ _ => nonzero

theorem toPoly_scale (p : Nat) [NeZero p] (a : Int) (c : List Int) :
    toPoly p (specScale a c p) = C (a : ZMod p) * toPoly p c := by
  rw [specScale, toPoly_trim]
  ext i
  rw [coeff_tabulate, coeff_C_mul, coeff_toPoly]
  split
  · rw [cast_fmod, Int.cast_mul]
  · rw [idx_beyond (by lia)]
    simp

theorem scale_canonical (p : Nat) [NeZero p] (a : Int) (c : List Int) : Canonical p (specScale a c p) := by
  rw [specScale]
  exact trim_canonical (reduced_tabulate p _ _)

theorem scale_defined (p : Int) (nonzero : p ≠ 0) (a : Int) (c : List Int) : specScaleDefined a c p :=
  fun _ _ => nonzero

theorem toPoly_mul (p : Nat) [NeZero p] (c d : List Int) :
    toPoly p (specMul c d p) = toPoly p c * toPoly p d := by
  rw [specMul]
  split
  · rename_i empty
    rcases empty with empty | empty
    · rw [List.length_eq_zero_iff.mp empty, toPoly_nil, zero_mul]
    · rw [List.length_eq_zero_iff.mp empty, toPoly_nil, mul_zero]
  · rw [toPoly_trim]
    ext i
    rw [coeff_tabulate, coeff_mul_toPoly]
    split
    · rw [cast_fmod]
    · rw [irange_empty (by lia)]
      simp

theorem mul_canonical (p : Nat) [NeZero p] (c d : List Int) : Canonical p (specMul c d p) := by
  rw [specMul]
  split
  · exact Canonical.nil p
  · exact trim_canonical (reduced_tabulate p _ _)

theorem mul_defined (p : Int) (nonzero : p ≠ 0) (c d : List Int) : specMulDefined c d p :=
  fun _ _ _ => nonzero

theorem pow_total (p : Nat) [NeZero p] (c : List Int) (n : Int) :
    specPowDefined c n p = true ∧ toPoly p (specPow c n p) = toPoly p c ^ n.toNat ∧
      Canonical p (specPow c n p) := by
  have nonzero : (p : Int) ≠ 0 := by have := NeZero.pos p; lia
  have value := Specs.powcoeffs.eq_def c n p
  have ok := Specs.powcoeffs.ok.eq_def c n p
  by_cases stop : n ≤ 0
  · simp only [stop, ↓reduceIte] at value
    refine ⟨by rw [ok]; exact decide_eq_true ⟨fun _ => nonzero, fun go => absurd stop go⟩, ?_, ?_⟩
    · rw [value, toPoly_trim, toPoly_singleton, cast_fmod, show n.toNat = 0 by lia]
      simp
    · rw [value]
      refine trim_canonical ?_
      simpa using reduced_tabulate p (fun _ => 1) 1
  · obtain ⟨defined, poly, _⟩ := pow_total p c (n - 1)
    simp only [stop, ↓reduceIte] at value
    refine ⟨by rw [ok]; exact decide_eq_true ⟨fun halt => absurd halt stop, fun _ => ⟨defined, mul_defined _ nonzero _ _⟩⟩, ?_, ?_⟩
    · rw [value, toPoly_mul, poly, ← pow_succ]
      congr 1
      lia
    · rw [value]
      exact mul_canonical p _ _
termination_by n.toNat
decreasing_by lia

theorem inverse_cast (p : Nat) [Fact p.Prime] (a : Int) (unit : (a : ZMod p) ≠ 0) :
    ((specInverse a p : Int) : ZMod p) = (a : ZMod p)⁻¹ :=
  cast_inverse p a unit

theorem step_length (c g : List Int) (p : Int) (nonempty : c ≠ []) :
    ((specStep c g p).length : Int) = c.length - 1 := by
  have positive := List.length_pos_iff.mpr nonempty
  rw [specStep]
  exact length_map_irange _ (by lia)

theorem step_defined (p : Int) (large : 2 ≤ p) (c : List Int) {g : List Int} (nonempty : g ≠ []) :
    specStepDefined c g p := by
  have positive := List.length_pos_iff.mpr nonempty
  exact fun _ _ => ⟨⟨by lia, le_rfl⟩, show 0 ≤ p - 2 by lia, by lia⟩

theorem toPoly_step (p : Nat) [Fact p.Prime] {c g : List Int} (nonempty : g ≠ [])
    (fits : g.length ≤ c.length) (unit : ((g⟦(g.length : Int)⟧ : Int) : ZMod p) ≠ 0) :
    toPoly p (specStep c g p) = toPoly p c -
      C (((c⟦(c.length : Int)⟧ : Int) : ZMod p) * ((g⟦(g.length : Int)⟧ : Int) : ZMod p)⁻¹) *
        (X ^ (c.length - g.length) * toPoly p g) := by
  have positive := List.length_pos_iff.mpr nonempty
  obtain ⟨gap, split⟩ : ∃ gap, c.length = g.length + gap := ⟨c.length - g.length, by lia⟩
  have difference : c.length - g.length = gap := by lia
  ext i
  rw [specStep, coeff_tabulate, coeff_sub, coeff_C_mul, coeff_X_pow_mul', coeff_toPoly, coeff_toPoly,
    difference]
  by_cases inside : (i : Int) < (c.length : Int) - 1
  · simp only [inside, ↓reduceIte]
    rw [cast_fmod]
    push_cast
    rw [inverse_cast p _ unit]
    by_cases shifted : gap ≤ i
    · have above : (i : Int) + 1 > (c.length : Int) - g.length := by lia
      simp only [above, shifted, ↓reduceIte]
      rw [show ((i - gap : Nat) : Int) + 1 = (i : Int) + 1 - ((c.length : Int) - g.length) by lia]
    · have below : ¬((i : Int) + 1 > (c.length : Int) - g.length) := by lia
      simp only [below, shifted, ↓reduceIte]
  · have shifted : gap ≤ i := by lia
    simp only [inside, shifted, ↓reduceIte]
    by_cases last : (i : Int) + 1 = c.length
    · rw [show ((i - gap : Nat) : Int) + 1 = g.length by lia, last]
      field_simp
      ring
    · rw [idx_beyond (c := c) (k := (i : Int) + 1) (by lia),
        idx_beyond (c := g) (k := ((i - gap : Nat) : Int) + 1) (by lia)]
      simp

theorem decided {P : Prop} {decision : Decidable P} (holds : P) : decide P = true := decide_eq_true holds

theorem tail_defined (p : Int) (large : 2 ≤ p) (c g : List Int) : specTailDefined c g p = true := by
  rw [Specs.division_tail.ok.eq_def]
  refine decided fun continues => ?_
  have nonempty : g ≠ [] := fun nil => continues (Or.inl (by simp [nil]))
  have fits : g.length ≤ c.length := by lia
  have positive := List.length_pos_iff.mpr nonempty
  have shorter := step_length c g p (fun nil => by simp [nil] at fits; lia)
  exact ⟨step_defined p large c nonempty, fun _ =>
    ⟨step_defined p large c nonempty, tail_defined p large (specStep c g p) g⟩⟩
termination_by c.length
decreasing_by lia

theorem tail_short (p : Int) (large : 2 ≤ p) {g : List Int} (nonempty : g ≠ []) (c : List Int) :
    (specTail c g p).length < g.length := by
  have positive := List.length_pos_iff.mpr nonempty
  have value := Specs.division_tail.eq_def c g p
  by_cases stop : g.length = 0 ∨ (c.length : Int) < g.length
  · simp only [stop, ↓reduceIte] at value
    rw [value]
    lia
  · have fits : g.length ≤ c.length := by lia
    have shorter := step_length c g p (fun nil => by simp [nil] at fits; lia)
    have guard : specStepDefined c g p ∧ ((specStep c g p).length : Int) < c.length :=
      ⟨step_defined p large c nonempty, by lia⟩
    simp only [stop, ↓reduceIte] at value
    rw [choose_then guard] at value
    rw [value]
    exact tail_short p large nonempty (specStep c g p)
termination_by c.length
decreasing_by lia

theorem tail_total (p : Nat) [Fact p.Prime] {g : List Int} (nonempty : g ≠ [])
    (unit : ((g⟦(g.length : Int)⟧ : Int) : ZMod p) ≠ 0) (c : List Int) :
    toPoly p (specTail c g p) % toPoly p g = toPoly p c % toPoly p g ∧
      ((∀ x ∈ c, 0 ≤ x ∧ x < p) → ∀ x ∈ specTail c g p, 0 ≤ x ∧ x < p) := by
  have positive := List.length_pos_iff.mpr nonempty
  have large : (2 : Int) ≤ p := by have := (Fact.out : p.Prime).two_le; lia
  have value := Specs.division_tail.eq_def c g p
  by_cases stop : g.length = 0 ∨ (c.length : Int) < g.length
  · simp only [stop, ↓reduceIte] at value
    rw [value]
    exact ⟨rfl, fun reduced => reduced⟩
  · have fits : g.length ≤ c.length := by lia
    have shorter := step_length c g p (fun nil => by simp [nil] at fits; lia)
    have guard : specStepDefined c g p ∧ ((specStep c g p).length : Int) < c.length :=
      ⟨step_defined p large c nonempty, by lia⟩
    simp only [stop, ↓reduceIte] at value
    rw [choose_then guard] at value
    obtain ⟨poly, reduced⟩ := tail_total p nonempty unit (specStep c g p)
    rw [value]
    refine ⟨?_, fun _ => reduced ?_⟩
    · have vanish (q : (ZMod p)[X]) : q * toPoly p g % toPoly p g = 0 :=
        EuclideanDomain.mod_eq_zero.mpr (dvd_mul_left _ _)
      rw [poly, toPoly_step p nonempty fits unit, ← mul_assoc, sub_mod, vanish, sub_zero]
    · rw [specStep]
      exact reduced_tabulate p _ _
termination_by c.length
decreasing_by lia

theorem trim_length (c : List Int) : (specTrim c).length ≤ c.length := (trim_total 0 c).1

theorem rem_short (p : Int) (large : 2 ≤ p) {g : List Int} (nonempty : g ≠ []) (c : List Int) :
    (specRem c g p).length < g.length := by
  have := tail_short p large nonempty c
  have := trim_length (specTail c g p)
  rw [specRem]
  lia

theorem rem_defined (p : Int) (large : 2 ≤ p) (c g : List Int) : specRemDefined c g p :=
  tail_defined p large c g

theorem toPoly_rem (p : Nat) [Fact p.Prime] {g : List Int} (canonical : Canonical p g) (nonempty : g ≠ [])
    (c : List Int) : toPoly p (specRem c g p) = toPoly p c % toPoly p g := by
  obtain ⟨same, _⟩ := tail_total p nonempty (canonical.leading nonempty) c
  have short := tail_short p (by have := (Fact.out : p.Prime).two_le; lia) nonempty c
  have nonzero := canonical.ne_zero nonempty
  have degree := canonical.natDegree nonempty
  rw [specRem, toPoly_trim, ← same]
  refine ((mod_eq_self_iff nonzero).mpr ?_).symm
  rw [degree_eq_natDegree nonzero]
  refine lt_of_lt_of_le (degree_toPoly_lt p _) ?_
  exact_mod_cast (show (specTail c g p).length ≤ (toPoly p g).natDegree by lia)

theorem rem_canonical (p : Nat) [Fact p.Prime] {c g : List Int} (canonical : Canonical p g)
    (nonempty : g ≠ []) (reduced : ∀ x ∈ c, 0 ≤ x ∧ x < p) : Canonical p (specRem c g p) := by
  obtain ⟨_, keeps⟩ := tail_total p nonempty (canonical.leading nonempty) c
  rw [specRem]
  exact trim_canonical (keeps reduced)

theorem one_reduced (p : Nat) [NeZero p] : ∀ x ∈ [Int.fmod 1 p], 0 ≤ x ∧ x < p := by
  simpa using reduced_tabulate p (fun _ => 1) 1

theorem powmod_defined (p : Int) (large : 2 ≤ p) (c : List Int) (n : Int) (g : List Int) :
    specPowmodDefined c n g p = true := by
  rw [Specs.powmod.ok.eq_def]
  exact decide_eq_true ⟨fun _ => ⟨by lia, rem_defined p large _ g⟩, fun _ =>
    ⟨powmod_defined p large c (n - 1) g, mul_defined p (by lia) _ _, rem_defined p large _ g⟩⟩
termination_by n.toNat
decreasing_by lia

theorem powmod_total (p : Nat) [Fact p.Prime] {g : List Int} (canonical : Canonical p g) (nonempty : g ≠ [])
    (c : List Int) (n : Int) :
    toPoly p (specPowmod c n g p) = toPoly p c ^ n.toNat % toPoly p g ∧
      Canonical p (specPowmod c n g p) := by
  have nonzero := canonical.ne_zero nonempty
  have value := Specs.powmod.eq_def c n g p
  by_cases stop : n ≤ 0
  · simp only [stop, ↓reduceIte] at value
    rw [value]
    refine ⟨?_, rem_canonical p canonical nonempty (one_reduced p)⟩
    rw [toPoly_rem p canonical nonempty, toPoly_singleton, cast_fmod, show n.toNat = 0 by lia]
    simp
  · obtain ⟨poly, _⟩ := powmod_total p canonical nonempty c (n - 1)
    simp only [stop, ↓reduceIte] at value
    rw [value]
    refine ⟨?_, rem_canonical p canonical nonempty (mul_canonical p _ _).reduced⟩
    have twice : toPoly p c ^ (n - 1).toNat % toPoly p g % toPoly p g =
        toPoly p c ^ (n - 1).toNat % toPoly p g :=
      (mod_eq_self_iff nonzero).mpr (degree_mod_lt _ nonzero)
    rw [toPoly_rem p canonical nonempty, toPoly_mul, poly, mul_mod, twice, ← mul_mod, ← pow_succ]
    congr 2
    lia
termination_by n.toNat
decreasing_by lia

theorem monic_defined (p : Int) (large : 2 ≤ p) (c : List Int) : specMonicDefined c p := by
  exact fun _ _ _ => ⟨show 0 ≤ p - 2 by lia, by lia⟩

theorem toPoly_monic (p : Nat) [Fact p.Prime] {c : List Int} (canonical : Canonical p c) (nonempty : c ≠ []) :
    toPoly p (specMonic c p) = C (((c⟦(c.length : Int)⟧ : Int) : ZMod p)⁻¹) * toPoly p c ∧
      (specMonic c p).length = c.length := by
  have positive := List.length_pos_iff.mpr nonempty
  have value : specMonic c p = (irange 1 (c.length : Int)).map
      (fun k => Int.fmod (c⟦k⟧ * specInverse c⟦(c.length : Int)⟧ p) p) := by
    rw [specMonic]
    simp only [show c.length ≠ 0 by lia, ↓reduceIte]
  rw [value]
  refine ⟨?_, by rw [List.length_map, length_irange]; lia⟩
  ext i
  rw [coeff_tabulate, coeff_C_mul, coeff_toPoly]
  split
  · rw [cast_fmod, Int.cast_mul, inverse_cast p _ (canonical.leading nonempty), mul_comm]
  · rw [idx_beyond (c := c) (k := (i : Int) + 1) (by lia)]
    simp

theorem gcd_defined (p : Int) (large : 2 ≤ p) (c g : List Int) : specGcdDefined c g p = true := by
  rw [Specs.polygcd.ok.eq_def]
  exact decide_eq_true ⟨fun _ => monic_defined p large c, fun _ =>
    ⟨rem_defined p large c g, fun guard => ⟨rem_defined p large c g, gcd_defined p large g (specRem c g p)⟩⟩⟩
termination_by g.length
decreasing_by lia

theorem gcd_total (p : Nat) [Fact p.Prime] {c g : List Int} (left : Canonical p c) (right : Canonical p g) :
    IsGcd (toPoly p (specGcd c g p)) (toPoly p c) (toPoly p g) ∧
      (specGcd c g p = [] ∨ (toPoly p (specGcd c g p)).natDegree + 1 = (specGcd c g p).length) := by
  have large : (2 : Int) ≤ p := by have := (Fact.out : p.Prime).two_le; lia
  have value := Specs.polygcd.eq_def c g p
  by_cases stop : g.length = 0
  · simp only [stop, ↓reduceIte] at value
    rw [value, List.length_eq_zero_iff.mp stop, toPoly_nil]
    by_cases empty : c = []
    · subst empty
      have nil : specMonic [] p = [] := by rw [specMonic]; simp
      rw [nil, toPoly_nil]
      exact ⟨⟨dvd_refl _, dvd_refl _, fun _ divides _ => divides⟩, Or.inl rfl⟩
    · obtain ⟨poly, length⟩ := toPoly_monic p left empty
      have unit := inv_ne_zero (left.leading empty)
      rw [poly, length, natDegree_C_mul unit]
      exact ⟨IsGcd.of_zero unit, Or.inr (left.natDegree empty)⟩
  · have nonempty : g ≠ [] := fun nil => stop (by simp [nil])
    have short := rem_short p large nonempty c
    have guard : specRemDefined c g p ∧ ((specRem c g p).length : Int) < g.length :=
      ⟨rem_defined p large c g, by lia⟩
    simp only [stop, ↓reduceIte] at value
    rw [choose_then guard] at value
    obtain ⟨gcd, length⟩ := gcd_total p right (rem_canonical p right nonempty left.reduced)
    rw [value]
    refine ⟨IsGcd.of_mod ?_, length⟩
    rwa [toPoly_rem p right nonempty] at gcd
termination_by g.length
decreasing_by exact short

theorem cubic_roots_card (p : Nat) [Fact p.Prime] (a b : Int) :
    specCubicRoots p a b =
      (Finset.univ.filter fun c : ZMod p =>
        (X ^ 3 + C (a : ZMod p) * X + C (b : ZMod p) : (ZMod p)[X]).eval c = 0).card := by
  have positive := (Fact.out : p.Prime).pos
  have root (x : Int) : (-x * x * x - a * x - b).fmod p = 0 ↔
      (X ^ 3 + C (a : ZMod p) * X + C (b : ZMod p) : (ZMod p)[X]).eval (x : ZMod p) = 0 := by
    rw [Int.fmod_eq_emod_of_nonneg _ (by positivity),
      ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast
    simp only [eval_add, eval_mul, eval_pow, eval_X, eval_C]
    constructor <;> intro vanishes <;> linear_combination -vanishes
  rw [specCubicRoots]
  simp_rw [root]
  rw [sum_representatives p (fun c : ZMod p =>
    if (X ^ 3 + C (a : ZMod p) * X + C (b : ZMod p) : (ZMod p)[X]).eval c = 0 then (1 : Int) else 0)]
  simp [Finset.sum_boole]

def rootCubic (p a b : Int) : List Int :=
  specAdd (specAdd (specPow [0, 1] 3 p) (specScale (a.fmod p) [0, 1] p) p) [b.fmod p] p

def rootCommon (p a b : Int) : List Int :=
  specGcd (rootCubic p a b) (specSub (specPowmod [0, 1] p (rootCubic p a b) p) [0, 1] p) p

theorem root_model (p : Nat) [Fact p.Prime] (a b : Int) :
    rootCubic p a b ≠ [] ∧ ((rootCommon p a b).length : Int) - 1 = specCubicRoots p a b := by
  let f : (ZMod p)[X] := X ^ 3 + C (a : ZMod p) * X + C (b : ZMod p)
  have cubic_poly : toPoly p (rootCubic p a b) = f := by
    rw [rootCubic, toPoly_add, toPoly_add, (pow_total p [0, 1] 3).2.1, toPoly_scale, toPoly_X,
      toPoly_singleton, cast_fmod, cast_fmod]
    rfl
  have cubic_canonical : Canonical p (rootCubic p a b) := add_canonical p _ _
  have nonzero : f ≠ 0 := by
    intro zero
    have top : f.coeff 3 = 1 := by
      simp only [f, coeff_add, coeff_X_pow, coeff_C_mul, coeff_X, coeff_C]
      norm_num
    rw [zero, coeff_zero] at top
    exact zero_ne_one top
  have nonempty : rootCubic p a b ≠ [] := by
    intro nil
    rw [nil, toPoly_nil] at cubic_poly
    exact nonzero cubic_poly.symm
  refine ⟨nonempty, ?_⟩
  obtain ⟨frobenius, _⟩ := powmod_total p cubic_canonical nonempty [0, 1] p
  rw [toPoly_X, cubic_poly, Int.toNat_natCast] at frobenius
  obtain ⟨gcd, length⟩ := gcd_total p cubic_canonical
    (sub_canonical p (specPowmod [0, 1] p (rootCubic p a b) p) [0, 1])
  rw [toPoly_sub, frobenius, toPoly_X, cubic_poly] at gcd
  have reduced : IsGcd (toPoly p (rootCommon p a b)) f (X ^ p - X) := by
    refine IsGcd.of_dvd_sub gcd ⟨-(X ^ p / f), ?_⟩
    have split := EuclideanDomain.div_add_mod (X ^ p : (ZMod p)[X]) f
    linear_combination split
  have degree := natDegree_gcd_frobenius p nonzero reduced
  have common_ne : toPoly p (rootCommon p a b) ≠ 0 := by
    intro zero
    have divides := reduced.left
    rw [zero, zero_dvd_iff] at divides
    exact nonzero divides
  have full : (toPoly p (rootCommon p a b)).natDegree + 1 = (rootCommon p a b).length := by
    refine length.resolve_left fun nil => common_ne ?_
    rw [rootCommon, nil, toPoly_nil]
  rw [cubic_roots_card, ← degree]
  lia

theorem in_ring_cons (characteristic field ring : Int) (old new : List Int) :
    specInRing (characteristic :: field :: ring :: old) new = characteristic :: field :: ring :: new := rfl

theorem coefficients_cons (characteristic field ring : Int) (c : List Int) :
    specCoefficients (characteristic :: field :: ring :: c) = c := by
  simp [specCoefficients, slice]
  lia

theorem idx_head (first : Int) (rest : List Int) : (first :: rest)⟦1⟧ = first := rfl

theorem idx_second (first second : Int) (rest : List Int) : (first :: second :: rest)⟦2⟧ = second := rfl

theorem canonical_holds {p : Nat} {c : List Int} (canonical : Canonical p c) : specCanonical c p := by
  refine ⟨fun k member => ?_, ?_⟩
  · obtain ⟨low, high⟩ := mem_irange.mp member
    exact canonical.reduced _ (idx_mem low high)
  · by_cases empty : c.length = 0
    · exact Or.inl empty
    · refine Or.inr (canonical.trimmed.resolve_left ?_)
      intro nil
      exact empty (by rw [nil]; rfl)

theorem fmod_reduced (p : Nat) [NeZero p] (a : Int) : 0 ≤ a.fmod p ∧ a.fmod p < p := by
  simpa using reduced_tabulate p (fun _ => a) 1

theorem x_canonical {p : Nat} (large : 2 ≤ (p : Int)) : Canonical p [0, 1] := by
  refine ⟨fun x member => ?_, Or.inr (by decide)⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at member
  lia

theorem pow_canonical (p : Nat) [NeZero p] (c : List Int) (n : Int) : Canonical p (specPow c n p) :=
  (pow_total p c n).2.2

theorem powmod_canonical (p : Nat) [Fact p.Prime] {g : List Int} (canonical : Canonical p g) (nonempty : g ≠ [])
    (c : List Int) (n : Int) : Canonical p (specPowmod c n g p) :=
  (powmod_total p canonical nonempty c n).2

theorem monic_canonical (p : Nat) [Fact p.Prime] {c : List Int} (canonical : Canonical p c) :
    Canonical p (specMonic c p) := by
  by_cases empty : c = []
  · subst empty
    have nil : specMonic [] p = [] := by rw [specMonic]; simp
    rw [nil]
    exact Canonical.nil p
  · obtain ⟨poly, length⟩ := toPoly_monic p canonical empty
    have positive := List.length_pos_iff.mpr empty
    refine ⟨?_, Or.inr ?_⟩
    · rw [specMonic]
      simp only [show c.length ≠ 0 by lia, ↓reduceIte]
      exact reduced_tabulate p _ _
    · intro zero
      have top := coeff_toPoly p (specMonic c p) (c.length - 1)
      rw [poly, coeff_C_mul, coeff_toPoly, show ((c.length - 1 : Nat) : Int) + 1 = c.length by lia] at top
      rw [length] at zero
      rw [zero, Int.cast_zero] at top
      exact mul_ne_zero (inv_ne_zero (canonical.leading empty)) (canonical.leading empty) top

theorem gcd_canonical (p : Nat) [Fact p.Prime] {c g : List Int} (left : Canonical p c) (right : Canonical p g) :
    Canonical p (specGcd c g p) := by
  have large : (2 : Int) ≤ p := by have := (Fact.out : p.Prime).two_le; lia
  have value := Specs.polygcd.eq_def c g p
  by_cases stop : g.length = 0
  · simp only [stop, ↓reduceIte] at value
    rw [value]
    exact monic_canonical p left
  · have nonempty : g ≠ [] := fun nil => stop (by simp [nil])
    have short := rem_short p large nonempty c
    have guard : specRemDefined c g p ∧ ((specRem c g p).length : Int) < g.length :=
      ⟨rem_defined p large c g, by lia⟩
    simp only [stop, ↓reduceIte] at value
    rw [choose_then guard] at value
    rw [value]
    exact gcd_canonical p right (rem_canonical p right nonempty left.reduced)
termination_by g.length
decreasing_by exact short

theorem prime_field_poly_cons {p : Nat} (large : 2 ≤ (p : Int)) (field ring : Int) {c : List Int}
    (canonical : Canonical p c) : Specs.prime_field_poly ((p : Int) :: field :: ring :: c) := by
  refine ⟨?_, large, ?_⟩
  · simp only [List.length_cons]; lia
  · rw [coefficients_cons]
    exact canonical_holds canonical

theorem same_ring_cons {p : Nat} (large : 2 ≤ (p : Int)) (field ring : Int) {c d : List Int}
    (left : Canonical p c) (right : Canonical p d) :
    Specs.same_ring ((p : Int) :: field :: ring :: c) ((p : Int) :: field :: ring :: d) := 
by
  refine ⟨prime_field_poly_cons large _ _ left, prime_field_poly_cons large _ _ right, ⟨?_, ?_, rfl⟩,
    ⟨?_, ?_, rfl⟩, ⟨?_, ?_, rfl⟩⟩ <;> simp only [List.length_cons] <;> lia

theorem pow_defined (p : Int) (nonzero : p ≠ 0) (c : List Int) (n : Int) : specPowDefined c n p = true := by
  rw [Specs.powcoeffs.ok.eq_def]
  exact decide_eq_true ⟨fun _ => nonzero, fun _ =>
    ⟨pow_defined p nonzero c (n - 1), mul_defined p nonzero _ _⟩⟩
termination_by n.toNat
decreasing_by lia

theorem add_length (c d : List Int) (p : Int) : (specAdd c d p).length ≤ max c.length d.length := by
  have := trim_length ((irange 1 (max (c.length : Int) d.length)).map (fun k =>
    Int.fmod ((if k ≤ (c.length : Int) then c⟦k⟧ else 0) + (if k ≤ (d.length : Int) then d⟦k⟧ else 0)) p))
  rw [List.length_map, length_irange] at this
  rw [specAdd]
  lia

theorem sub_length (c d : List Int) (p : Int) : (specSub c d p).length ≤ max c.length d.length := by
  have := trim_length ((irange 1 (max (c.length : Int) d.length)).map (fun k =>
    Int.fmod ((if k ≤ (c.length : Int) then c⟦k⟧ else 0) - (if k ≤ (d.length : Int) then d⟦k⟧ else 0)) p))
  rw [List.length_map, length_irange] at this
  rw [specSub]
  lia

theorem scale_length (a : Int) (c : List Int) (p : Int) : (specScale a c p).length ≤ c.length := by
  have := trim_length ((irange 1 (c.length : Int)).map (fun k => Int.fmod (a * c⟦k⟧) p))
  rw [List.length_map, length_irange] at this
  rw [specScale]
  lia

theorem mul_length (c d : List Int) (p : Int) : (specMul c d p).length ≤ c.length + d.length := by
  rw [specMul]
  split
  · simp
  · refine le_trans (trim_length _) ?_
    rw [List.length_map, length_irange]
    lia

theorem pow_length (c : List Int) (n p : Int) : (specPow c n p).length ≤ 1 + n.toNat * c.length := by
  have value := Specs.powcoeffs.eq_def c n p
  by_cases stop : n ≤ 0
  · simp only [stop, ↓reduceIte] at value
    rw [value]
    have := trim_length [Int.fmod 1 p]
    simp only [List.length_cons, List.length_nil] at this
    lia
  · simp only [stop, ↓reduceIte] at value
    have previous := pow_length c (n - 1) p
    have product := mul_length (specPow c (n - 1) p) c p
    have unfold : n.toNat * c.length = (n - 1).toNat * c.length + c.length := by
      rw [show n.toNat = (n - 1).toNat + 1 by lia, Nat.add_mul, Nat.one_mul]
    rw [value]
    lia
termination_by n.toNat
decreasing_by lia

theorem powmod_length (p : Int) (large : 2 ≤ p) {g : List Int} (nonempty : g ≠ []) (c : List Int) (n : Int) :
    (specPowmod c n g p).length < g.length := by
  rw [Specs.powmod.eq_def]
  split <;> exact rem_short p large nonempty _

theorem monic_length (c : List Int) (p : Int) : (specMonic c p).length = c.length := by
  rw [specMonic]
  split
  · rfl
  · rw [List.length_map, length_irange]
    lia

theorem gcd_length (p : Int) (large : 2 ≤ p) (c g : List Int) :
    (specGcd c g p).length ≤ max c.length g.length := by
  have value := Specs.polygcd.eq_def c g p
  by_cases stop : g.length = 0
  · simp only [stop, ↓reduceIte] at value
    rw [value, monic_length]
    lia
  · have nonempty : g ≠ [] := fun nil => stop (by simp [nil])
    have short := rem_short p large nonempty c
    have guard : specRemDefined c g p ∧ ((specRem c g p).length : Int) < g.length :=
      ⟨rem_defined p large c g, by lia⟩
    simp only [stop, ↓reduceIte] at value
    rw [choose_then guard] at value
    have next := gcd_length p large g (specRem c g p)
    rw [value]
    lia
termination_by g.length
decreasing_by exact short

theorem in_ring_length (f c : List Int) : (specInRing f c).length ≤ 3 + c.length := by
  simp only [specInRing, List.length_append, length_slice]
  lia

theorem coefficients_length (f : List Int) : (specCoefficients f).length = f.length - 3 := by
  simp only [specCoefficients, length_slice]
  lia

theorem in_ring_defined {f : List Int} (long : (f.length : Int) ≥ 3) (c : List Int) :
    Specs.in_ring.ok f c :=
  Or.inr ⟨le_rfl, long⟩

theorem ring_result_valid (f : List Int) {c : List Int} (short : (c.length : Int) + 3 ≤ IntTy.i64.max) :
    (View.list View.big).ok (specInRing f c) := by
  have bound := in_ring_length f c
  have low : IntTy.i64.min ≤ 0 := by decide
  exact ⟨fun _ _ => trivial, by lia, by lia⟩

theorem coefficients_cast {f : List Int} (long : (f.length : Int) ≥ 3) :
    ((specCoefficients f).length : Int) = f.length - 3 := by
  rw [coefficients_length]
  lia

theorem root_cubic_canonical (p : Nat) [NeZero p] (a b : Int) : Canonical p (rootCubic p a b) :=
  add_canonical p _ _

theorem root_common_canonical (p : Nat) [Fact p.Prime] (a b : Int) : Canonical p (rootCommon p a b) :=
  gcd_canonical p (root_cubic_canonical p a b) (sub_canonical p _ _)

end Schoof
