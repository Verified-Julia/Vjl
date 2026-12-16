/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Polynomials
import Schoof.Evaluation
import Vjl.Proof.Logic.Verify
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic

open Schoof.Specs renaming trim → specTrim
open Schoof.Specs renaming submod → specSub
open Schoof.Specs renaming mulmod → specMul
open Schoof.Specs renaming two_torsion → specTwoTorsion
open Schoof.Specs.two_torsion renaming ok → specTwoTorsionDefined
open Schoof.Specs renaming third_division → specThird
open Schoof.Specs.third_division renaming ok → specThirdDefined
open Schoof.Specs renaming fourth_division → specFourth
open Schoof.Specs.fourth_division renaming ok → specFourthDefined
open Schoof.Specs renaming small_division → specSmall
open Schoof.Specs.small_division renaming ok → specSmallDefined
open Schoof.Specs renaming even_division → specEven
open Schoof.Specs.even_division renaming ok → specEvenDefined
open Schoof.Specs renaming odd_division → specOdd
open Schoof.Specs.odd_division renaming ok → specOddDefined
open Schoof.Specs.division_step renaming big__big__vec_big__vec_big__vec_big__vec_big__vec_big__i64__big → specRecurrence
open Schoof.Specs.division_step.big__big__vec_big__vec_big__vec_big__vec_big__vec_big__i64__big renaming ok → specRecurrenceDefined
open Schoof.Specs renaming division_coefficients → specDivision
open Schoof.Specs.division_coefficients renaming ok → specDivisionDefined
open Vjl Vjl.Logic Vjl.PrimeFieldPolynomials Polynomial WeierstrassCurve

namespace Schoof

theorem toPoly_cons (p : Nat) (x : Int) (c : List Int) :
    toPoly p (x :: c) = C (x : ZMod p) + X * toPoly p c := by
  ext i
  rw [coeff_toPoly, coeff_add, coeff_C]
  cases i with
  | zero => simp [idx]
  | succ i =>
    rw [coeff_X_mul, coeff_toPoly]
    have shifted : (x :: c)⟦((i + 1 : Nat) : Int) + 1⟧ = c⟦(i : Int) + 1⟧ := by
      unfold idx
      rw [show (((i + 1 : Nat) : Int) + 1 - 1).toNat = i + 1 by lia, show ((i : Int) + 1 - 1).toNat = i by lia]
      rfl
    rw [shifted]
    simp

theorem choose_else {α : Type} {condition : Prop} [Decidable condition] (fails : ¬condition) (a b : α) :
    (if condition then a else b) = b := by
  simp [fails]

theorem reduced_map (p : Nat) [NeZero p] (c : List Int) :
    ∀ x ∈ c.map (fun v => Int.fmod v p), 0 ≤ x ∧ x < p := by
  intro x member
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp member
  exact fmod_reduced p v

section Curve

variable (p : Nat) [NeZero p] (a b : Int)

theorem modulus_ne_zero : (p : Int) ≠ 0 := by exact_mod_cast NeZero.ne p

theorem two_torsion_total :
    specTwoTorsionDefined a b p ∧ Canonical p (specTwoTorsion a b p) ∧
      toPoly p (specTwoTorsion a b p) = (curve (a : ZMod p) (b : ZMod p)).Ψ₂Sq := by
  have nonzero := modulus_ne_zero p
  refine ⟨nonzero,
    trim_canonical (reduced_map p [4 * b, 4 * a, 0, 4]), ?_⟩
  rw [specTwoTorsion, toPoly_trim]
  simp [toPoly_cons, toPoly_nil, cast_fmod, Ψ₂Sq, b₂, b₄, b₆]
  simp only [C_ofNat]
  ring

theorem third_total :
    specThirdDefined a b p ∧ Canonical p (specThird a b p) ∧
      toPoly p (specThird a b p) = (curve (a : ZMod p) (b : ZMod p)).Ψ₃ := by
  have nonzero := modulus_ne_zero p
  refine ⟨nonzero,
    trim_canonical (reduced_map p [(-a) * a, 12 * b, 6 * a, 0, 3]), ?_⟩
  rw [specThird, toPoly_trim]
  simp [toPoly_cons, toPoly_nil, cast_fmod, Ψ₃, b₂, b₄, b₆, b₈]
  simp only [C_ofNat]
  ring

theorem fourth_total :
    specFourthDefined a b p ∧ Canonical p (specFourth a b p) ∧
      toPoly p (specFourth a b p) = (curve (a : ZMod p) (b : ZMod p)).preΨ₄ := by
  have nonzero := modulus_ne_zero p
  refine ⟨nonzero,
    trim_canonical (reduced_map p
      [(-2) * a * a * a - 16 * b * b, (-8) * a * b, (-10) * a * a, 40 * b, 10 * a, 0, 2]), ?_⟩
  rw [specFourth, toPoly_trim]
  simp [toPoly_cons, toPoly_nil, cast_fmod, preΨ₄, b₂, b₄, b₆, b₈]
  simp only [C_ofNat]
  ring

theorem small_total (n : Nat) (small : n ≤ 4) :
    specSmallDefined a b n p ∧ Canonical p (specSmall a b n p) ∧
      toPoly p (specSmall a b n p) = (curve (a : ZMod p) (b : ZMod p)).preΨ' n := by
  have nonzero := modulus_ne_zero p
  refine ⟨fun _ => ⟨fun _ => nonzero,
    fun _ => ⟨fun _ => (third_total p a b).1, fun _ => (fourth_total p a b).1⟩⟩, ?_⟩
  have unit : Canonical p (specTrim [Int.fmod 1 p]) ∧ toPoly p (specTrim [Int.fmod 1 p]) = 1 := by
    refine ⟨trim_canonical (reduced_map p [1]), ?_⟩
    rw [toPoly_trim, toPoly_singleton, cast_fmod]
    simp
  interval_cases n
  · have value : specSmall a b ((0 : Nat) : Int) p = [] := by
      unfold specSmall
      rw [choose_then (by decide)]
    rw [value, toPoly_nil, preΨ'_zero]
    exact ⟨Canonical.nil p, rfl⟩
  · have value : specSmall a b ((1 : Nat) : Int) p = specTrim [Int.fmod 1 p] := by
      unfold specSmall
      rw [choose_else (by decide), choose_then (by decide)]
    rw [value, preΨ'_one]
    exact unit
  · have value : specSmall a b ((2 : Nat) : Int) p = specTrim [Int.fmod 1 p] := by
      unfold specSmall
      rw [choose_else (by decide), choose_then (by decide)]
    rw [value, preΨ'_two]
    exact unit
  · have value : specSmall a b ((3 : Nat) : Int) p = specThird a b p := by
      unfold specSmall
      rw [choose_else (by decide), choose_else (by decide), choose_then (by decide)]
    rw [value, preΨ'_three]
    exact (third_total p a b).2
  · have value : specSmall a b ((4 : Nat) : Int) p = specFourth a b p := by
      unfold specSmall
      rw [choose_else (by decide), choose_else (by decide), choose_else (by decide)]
    rw [value, preΨ'_four]
    exact (fourth_total p a b).2

theorem recurrence_total (lowest lower middle upper uppermost : List Int) (n : Int) :
    specRecurrenceDefined a b lowest lower middle upper uppermost n p ∧
      Canonical p (specRecurrence a b lowest lower middle upper uppermost n p) ∧
      toPoly p (specRecurrence a b lowest lower middle upper uppermost n p) =
        if n.fmod 2 = 0 then
          toPoly p middle * (toPoly p uppermost * toPoly p lower ^ 2 - toPoly p lowest * toPoly p upper ^ 2)
        else if (n.tdiv 2).fmod 2 = 0 then
          (curve (a : ZMod p) (b : ZMod p)).Ψ₂Sq ^ 2 * toPoly p uppermost * toPoly p middle ^ 3 -
            toPoly p lower * toPoly p upper ^ 3
        else
          toPoly p uppermost * toPoly p middle ^ 3 -
            (curve (a : ZMod p) (b : ZMod p)).Ψ₂Sq ^ 2 * toPoly p lower * toPoly p upper ^ 3 := by
  have nonzero := modulus_ne_zero p
  have torsion := two_torsion_total p a b
  refine ⟨?_, ?_, ?_⟩
  · unfold specRecurrenceDefined specEvenDefined specOddDefined
    repeat' first
      | exact mul_defined _ nonzero _ _
      | exact sub_defined _ nonzero _ _
      | exact torsion.1
      | intro _
      | apply And.intro
  · unfold specRecurrence specEven specOdd
    split_ifs
    · exact mul_canonical p _ _
    · exact sub_canonical p _ _
    · exact sub_canonical p _ _
  · unfold specRecurrence specEven specOdd
    by_cases even : n.fmod 2 = 0
    · rw [choose_then even, choose_then even]
      simp only [toPoly_mul, toPoly_sub]
      ring
    · rw [choose_else even, choose_else even]
      by_cases first : (n.tdiv 2).fmod 2 = 0
      · rw [choose_then (decide_eq_true first), choose_then first]
        simp only [toPoly_mul, toPoly_sub, torsion.2.2]
        ring
      · rw [choose_else (by simpa using first), choose_else first]
        simp only [toPoly_mul, toPoly_sub, torsion.2.2]
        ring

theorem division_unfold (n k : Nat) (large : 5 ≤ n) (half : n / 2 = k + 2) :
    specDivision a b n p = specRecurrence a b (specDivision a b k p) (specDivision a b (k + 1 : Nat) p)
      (specDivision a b (k + 2 : Nat) p) (specDivision a b (k + 3 : Nat) p) (specDivision a b (k + 4 : Nat) p) n p ∧
    (specDivisionDefined a b k p = true → specDivisionDefined a b (k + 1 : Nat) p = true →
      specDivisionDefined a b (k + 2 : Nat) p = true → specDivisionDefined a b (k + 3 : Nat) p = true →
      specDivisionDefined a b (k + 4 : Nat) p = true → specDivisionDefined a b n p = true) := by
  have big : ¬(n : Int) ≤ 4 := by lia
  have halved : Int.tdiv (n : Int) 2 = ((k + 2 : Nat) : Int) := by
    rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)]
    lia
  have lowest : ((k + 2 : Nat) : Int) - 2 = k := by lia
  have lower : ((k + 2 : Nat) : Int) - 1 = (k + 1 : Nat) := by lia
  have upper : ((k + 2 : Nat) : Int) + 1 = (k + 3 : Nat) := by lia
  have uppermost : ((k + 2 : Nat) : Int) + 2 = (k + 4 : Nat) := by lia
  constructor
  · rw [specDivision, choose_else big, halved, lowest, lower, upper, uppermost]
  · intro d0 d1 d2 d3 d4
    rw [specDivisionDefined, decide_eq_true_iff, halved, lowest, lower, upper, uppermost]
    exact ⟨fun small => absurd small big, fun _ => ⟨d0, d1, d2, d3, d4, (recurrence_total p a b ..).1⟩⟩

theorem division_total (n : Nat) :
    specDivisionDefined a b n p = true ∧ Canonical p (specDivision a b n p) ∧
      toPoly p (specDivision a b n p) = (curve (a : ZMod p) (b : ZMod p)).preΨ' n := by
  induction n using Nat.strong_induction_on with
  | _ n step =>
    by_cases small : n ≤ 4
    · have bound : (n : Int) ≤ 4 := by exact_mod_cast small
      obtain ⟨defined, canonical, value⟩ := small_total p a b n small
      refine ⟨?_, ?_, ?_⟩
      · rw [specDivisionDefined, decide_eq_true_iff]
        exact ⟨fun _ => defined, fun large => absurd bound large⟩
      · rw [specDivision, choose_then bound]
        exact canonical
      · rw [specDivision, choose_then bound]
        exact value
    · obtain ⟨m, rfl | rfl⟩ : ∃ m, n = 2 * (m + 3) ∨ n = 2 * (m + 2) + 1 := by
        rcases Nat.even_or_odd' n with ⟨j, rfl | rfl⟩
        · exact ⟨j - 3, Or.inl (by lia)⟩
        · exact ⟨j - 2, Or.inr (by lia)⟩
      · obtain ⟨unfolded, defined⟩ := division_unfold p a b (2 * (m + 3)) (m + 1) (by lia) (by lia)
        simp only [Nat.add_assoc, Nat.reduceAdd] at unfolded defined
        have h0 := step (m + 1) (by lia)
        have h1 := step (m + 2) (by lia)
        have h2 := step (m + 3) (by lia)
        have h3 := step (m + 4) (by lia)
        have h4 := step (m + 5) (by lia)
        have total := recurrence_total p a b (specDivision a b (m + 1 : Nat) p) (specDivision a b (m + 2 : Nat) p)
          (specDivision a b (m + 3 : Nat) p) (specDivision a b (m + 4 : Nat) p) (specDivision a b (m + 5 : Nat) p)
          ((2 * (m + 3) : Nat) : Int)
        have even : (((2 * (m + 3) : Nat) : Int)).fmod 2 = 0 := by
          rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]
          lia
        rw [choose_then even] at total
        refine ⟨defined h0.1 h1.1 h2.1 h3.1 h4.1, ?_, ?_⟩
        · rw [unfolded]
          exact total.2.1
        · rw [unfolded, total.2.2, h0.2.2, h1.2.2, h2.2.2, h3.2.2, h4.2.2, preΨ'_even]
          ring
      · obtain ⟨unfolded, defined⟩ := division_unfold p a b (2 * (m + 2) + 1) m (by lia) (by lia)
        have h0 := step m (by lia)
        have h1 := step (m + 1) (by lia)
        have h2 := step (m + 2) (by lia)
        have h3 := step (m + 3) (by lia)
        have h4 := step (m + 4) (by lia)
        have total := recurrence_total p a b (specDivision a b m p) (specDivision a b (m + 1 : Nat) p)
          (specDivision a b (m + 2 : Nat) p) (specDivision a b (m + 3 : Nat) p) (specDivision a b (m + 4 : Nat) p)
          ((2 * (m + 2) + 1 : Nat) : Int)
        have odd : ¬(((2 * (m + 2) + 1 : Nat) : Int)).fmod 2 = 0 := by
          rw [Int.fmod_eq_emod_of_nonneg _ (by decide)]
          lia
        have halved : Int.tdiv ((2 * (m + 2) + 1 : Nat) : Int) 2 = (m : Int) + 2 := by
          rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)]
          lia
        rw [choose_else odd, halved, Int.fmod_eq_emod_of_nonneg _ (by decide)] at total
        refine ⟨defined h0.1 h1.1 h2.1 h3.1 h4.1, ?_, ?_⟩
        · rw [unfolded]
          exact total.2.1
        · by_cases parity : Even m
          · have first : ((m : Int) + 2) % 2 = 0 := by
              obtain ⟨r, rfl⟩ := parity
              lia
            rw [unfolded, total.2.2, choose_then first, h1.2.2, h2.2.2, h3.2.2, h4.2.2, preΨ'_odd,
              choose_then parity, choose_then parity]
            ring
          · have first : ¬((m : Int) + 2) % 2 = 0 := by
              obtain ⟨r, rfl⟩ := Nat.not_even_iff_odd.mp parity
              lia
            rw [unfolded, total.2.2, choose_else first, h1.2.2, h2.2.2, h3.2.2, h4.2.2, preΨ'_odd,
              choose_else parity, choose_else parity]
            ring

theorem division_ne_nil [Fact p.Prime] (n : Nat)
    (nonzero : (curve (a : ZMod p) (b : ZMod p)).preΨ' n ≠ 0) : specDivision a b n p ≠ [] := by
  intro empty
  apply nonzero
  rw [← (division_total p a b n).2.2, empty, toPoly_nil]

theorem division_length (n : Nat) : (specDivision a b n p).length ≤ n ^ 2 / 2 + 1 := by
  obtain ⟨_, canonical, value⟩ := division_total p a b n
  by_cases empty : specDivision a b n p = []
  · rw [empty]
    exact Nat.zero_le _
  · have degree := canonical.natDegree empty
    rw [value] at degree
    have bound := (curve (a : ZMod p) (b : ZMod p)).natDegree_preΨ'_le n
    have halved : (n ^ 2 - if Even n then 4 else 1) / 2 ≤ n ^ 2 / 2 := Nat.div_le_div_right (Nat.sub_le _ _)
    lia

end Curve

theorem realize_division : lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.spec, lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.requires, lib_Hecke_divpol_g_short__EllipticCurve_FqFieldElem__i64__FqPolyRingElem.ensures] at hpre ⊢
  obtain ⟨data, n, x, arguments, valid_data, valid_n, valid_x, large, _, _, ⟨positive, small⟩, long, _⟩ := hpre
  obtain ⟨q, characteristic⟩ : ∃ q : Nat, (q : Int) = data.1 := ⟨data.1.toNat, by lia⟩
  obtain ⟨m, index⟩ : ∃ m : Nat, (m : Int) = n := ⟨n.toNat, by lia⟩
  have : NeZero q := ⟨by lia⟩
  have total := division_total q data.2.2.1 data.2.2.2 m
  have length := division_length q data.2.2.1 data.2.2.2 m
  rw [characteristic, index] at total length
  refine ⟨_, heap, data, n, x, _, arguments, valid_data, valid_n, valid_x, rfl, ?_, Frame.refl .., total.1,
    in_ring_defined (by lia) _, rfl⟩
  apply ring_result_valid
  have bound : m ≤ 2147483647 := by
    have limit : IntTy.i32.max = 2147483647 := by decide
    lia
  have square : m ^ 2 ≤ 2147483647 ^ 2 := Nat.pow_le_pow_left bound 2
  have limit : IntTy.i64.max = 9223372036854775807 := by decide
  rw [limit]
  lia

end Schoof
