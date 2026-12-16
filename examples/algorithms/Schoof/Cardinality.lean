/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Schoof
import Schoof.Evaluation
import NumberTheory.PrimeResidues
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

open Schoof.Specs renaming cardinality → specCardinality
open Schoof.Specs renaming curve_input → specCurveInput

open Vjl Vjl.Logic Vjl.PrimeResidues
namespace Schoof

theorem cardinality_eq_points (p : Nat) [Fact p.Prime] (a b : Int)
    [(curve (a : ZMod p) (b : ZMod p)).IsElliptic] :
    specCardinality p a b = (Nat.card (curve (a : ZMod p) (b : ZMod p)).Point : Int) := by
  classical
  let W := curve (a : ZMod p) (b : ZMod p)
  have hp := (Fact.out : p.Prime).pos
  have test (x y : Int) :
      (y*y-x*x*x-a*x-b).fmod p = 0 ↔ W.Equation x y := by
    rw [Int.fmod_eq_emod_of_nonneg _ (by positivity),
      ← Int.dvd_iff_emod_eq_zero, ← ZMod.intCast_zmod_eq_zero_iff_dvd,
      WeierstrassCurve.Affine.equation_iff']
    push_cast
    dsimp [W, curve]
    constructor <;> intro h <;> linear_combination h
  let f (x y : ZMod p) : Int := if W.Equation x y then 1 else 0
  have hsum : specCardinality p a b = 1 + ∑ x, ∑ y, f x y := by
    unfold specCardinality
    simp_rw [test]
    change 1 + ((irange 0 (p-1)).map (fun x : Int =>
      ((irange 0 (p-1)).map (fun y : Int => f x y)).sum)).sum = _
    simp only [sum_representatives]
    rw [sum_representatives p (fun x => ∑ y, f x y)]
  rw [hsum, Nat.card_congr W.pointEquiv]
  change 1 + (∑ x, ∑ y, f x y) = (Nat.card (Option {xy : ZMod p × ZMod p // W.Equation xy.1 xy.2}) : Int)
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype,
    ← Finset.sum_product', Finset.univ_product_univ]
  simp [f, Finset.sum_boole, add_comm]

theorem input_prime {p a b : Int} (input : specCurveInput p a b) : p.toNat.Prime := by
  have large := input.1.1
  have cast : ((p.toNat : Nat) : Int) = p := Int.toNat_of_nonneg (by lia)
  refine prime_of_trial_division (by lia) fun d member => ?_
  rw [cast] at member ⊢
  exact input.1.2 d member

theorem input_elliptic (p : Nat) [Fact p.Prime] {a b : Int} (input : specCurveInput p a b) :
    (curve (a : ZMod p) (b : ZMod p)).IsElliptic := by
  have h5 := input.1.1
  have disc : ((4*a*a*a + 27*b*b : Int) : ZMod p) ≠ 0 := by
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero,
      ← Int.fmod_eq_emod_of_nonneg _ (by positivity)]
    exact input.2.2.2
  have two : (2 : ZMod p) ≠ 0 := by
    rw [← Int.cast_ofNat (R := ZMod p) (n := 2)]
    rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd, Int.dvd_iff_emod_eq_zero,
      Int.emod_eq_of_lt (by decide) (lt_of_lt_of_le (by decide : (2:Int) < 5) h5)]
    decide
  constructor
  apply isUnit_iff_ne_zero.mpr
  convert! mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 4 two)) disc using 1
  dsimp [curve, WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
    WeierstrassCurve.b₆, WeierstrassCurve.b₈]
  push_cast
  ring

end Schoof
