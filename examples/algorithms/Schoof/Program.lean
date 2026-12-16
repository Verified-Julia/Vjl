/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Schoof.Preparation
import Vjl.Proof.Logic.Verify

open Schoof.Specs renaming cardinality → specCardinality
open Schoof.Specs renaming curve_algebra → specCurveAlgebra
open Schoof.Specs renaming curve_point → specCurvePoint
open Schoof.Specs renaming coordinate → specCoordinate
open Schoof.Specs renaming proper_factor → specProperFactor
open Schoof.Specs renaming curve_input → specCurveInput
open Schoof.Specs renaming coefficients → specCoefficients

open Vjl Vjl.Logic Vjl.PrimeResidues
namespace Schoof

structure Loop (p a b order modulus : Int) : Prop where
  positive : 0 < modulus
  canonical : order = specCardinality p a b % modulus

abbrev ProbeValue : Type :=
  (List Int × List Int × List Int × List Int × Unit) × (Bool × List Int × List Int × Unit) ×
    (Bool × List Int × List Int × Unit) × (Bool × List Int × List Int × Unit) × Unit

noncomputable instance closureDecidable (q : Nat) [Fact q.Prime] : DecidableEq (AlgebraicClosure (ZMod q)) :=
  Classical.decEq _

def Probing (p a b ell : Int) (probe : ProbeValue) (k : Int) : Prop :=
  ∃ (q n m : Nat) (F R : Int) (g x u : List Int) (_ : Fact q.Prime)
    (_ : (curve ((a : Int) : ZMod q) ((b : Int) : ZMod q)).IsElliptic),
    p = q ∧ ell = n ∧ q = 2 * m + 1 ∧ probe.1.1 = (q : Int) :: F :: R :: g ∧ probe.2.1.1 = true ∧
    specCurveAlgebra probe.1.1 probe.1.2.1 probe.1.2.2.1 probe.1.2.2.2.1 ∧
    Search q g probe.1.2.1 probe.1.2.2.1 probe.1.2.2.2.1 (AlgebraicClosure (ZMod q)) (a : ZMod q) (b : ZMod q) F R n
      x u probe.2.1.2.1 probe.2.1.2.2.1 probe.2.2.1.1 probe.2.2.1.2.1 probe.2.2.1.2.2.1 ∧
    0 ≤ k ∧
    Reached q g probe.1.2.1 probe.1.2.2.1 probe.1.2.2.2.1 (AlgebraicClosure (ZMod q)) F R probe.2.1.2.1
      probe.2.1.2.2.1 k.toNat probe.2.2.2.1.1 probe.2.2.2.1.2.1 probe.2.2.2.1.2.2.1 ∧
    k ≤ (p + 1 - specCardinality p a b) % ell ∧
    frobeniusTrace (a : ZMod q) (b : ZMod q) % n = (p + 1 - specCardinality p a b) % ell

noncomputable def traceBound (probe : ProbeValue) : Int :=
  open Classical in
  if known : ∃ t : Int × Int × Int × Int, Probing t.1 t.2.1 t.2.2.1 t.2.2.2 probe 0 then
    (known.choose.1 + 1 - specCardinality known.choose.1 known.choose.2.1 known.choose.2.2.1) % known.choose.2.2.2
  else 0

vjl_spec at_target ghost (p a b ell k : Int)
  requires Probing p a b ell probe k
  ensures (result = true ↔ probe.2.2.2.1.1 = probe.2.2.1.1 ∧
    (probe.2.2.2.1.1 = true → probe.2.2.2.1.2.1 = probe.2.2.1.2.1 ∧ probe.2.2.2.1.2.2.1 = probe.2.2.1.2.2.1))
vjl_spec advance ghost (p a b ell k : Int)
  requires Probing p a b ell probe k ∧ k < (p + 1 - specCardinality p a b) % ell
  ensures Probing p a b ell result (k + 1)
vjl_spec trace_residue ghost (p a b ell : Int)
  requires Probing p a b ell probe 0
  ensures result = (p + 1 - specCardinality p a b) % ell
vjl_loop trace_residue.loop1
  invariant Probing p a b ell current candidate
  decreasing traceBound probe - candidate

structure Candidate (p modulus ell : Int) : Prop where
  prime : Nat.Prime ell.toNat
  low : 3 ≤ ell
  high : ell ≤ 113
  earlier : ∀ r : Nat, r.Prime → 3 ≤ r → (r : Int) < ell → (r : Int) = p ∨ (r : Int) ∣ modulus

structure Factor (p a b modulus ell : Int) (field : Int × Int × Unit) (ring : Int × Int × Int × Unit)
    (x h : List Int) : Prop where
  prime : Nat.Prime ell.toNat
  low : 3 ≤ ell
  high : ell ≤ 113
  distinct : ell ≠ p
  coprime : ¬modulus.fmod ell = 0
  characteristic : field.1 = p
  base : ring.1 = p ∧ ring.2.1 = field.2.1
  generator : x = [p, field.2.1, ring.2.2.1, 0, 1]
  shape : h = p :: field.2.1 :: ring.2.2.1 :: specCoefficients h
  canonical : Vjl.PrimeFieldPolynomials.Canonical p.toNat (specCoefficients h)
  long : 2 ≤ (specCoefficients h).length
  short : h.length ≤ 20000
  divides : Vjl.PrimeFieldPolynomials.toPoly p.toNat (specCoefficients h) ∣
    (curve ((a : Int) : ZMod p.toNat) ((b : Int) : ZMod p.toNat)).preΨ ell.toNat

vjl_spec prepare
  requires specCurveInput p a b ∧ 1 ≤ modulus ∧ modulus ≤ p * p + 1
  ensures result.1 ≥ 2 ∧ (modulus * result.2.2.1).fmod result.1 = 1 ∧ Probing p a b result.1 result.2.1 0
vjl_loop prepare.loop1
  invariant Candidate p modulus ell
  decreasing 113 - ell
vjl_loop prepare.loop2
  invariant Factor p a b modulus ell field ring x h
  decreasing (h.length : Int)
vjl_spec schoof
vjl_loop schoof.loop1
  invariant Loop p a b order modulus
  decreasing p*p+2-modulus

def Reciprocal (h d : List Int) (result : Bool × List Int × List Int × Unit) : Prop :=
  ∀ (q : Nat) (F R : Int) (g : List Int) (_ : Fact q.Prime), h = (q : Int) :: F :: R :: g → Modulus q F R g →
    (result.1 = true → Member q F R g result.2.1 ∧ cls q g d * cls q g result.2.1 = 1) ∧
    (result.1 = false → specProperFactor h result.2.2.1) ∧
    (result.1 = false → ¬IsUnit (cls q g d))

def Refused (algebra : List Int × List Int × List Int × List Int × Unit)
    (left right : Bool × List Int × List Int × Unit) : Prop :=
  ∀ (q : Nat) (F R : Int) (g : List Int) (_ : Fact q.Prime), algebra.1 = (q : Int) :: F :: R :: g → Modulus q F R g →
    left.1 = true ∧
    ((left.2.1 = right.2.1 ∧ ¬left.2.2.1 = right.2.2.1 ∧
      ¬left.2.2.1 = Specs.residue_negation right.2.2.1) ∨
    (left.2.1 = right.2.1 ∧ ¬IsUnit (2 * cls q g algebra.2.2.2.1 * cls q g left.2.2.1)) ∨
    (¬left.2.1 = right.2.1 ∧ ¬IsUnit (cls q g right.2.1 - cls q g left.2.1)))

def Multiplied (algebra : List Int × List Int × List Int × List Int × Unit) (n : Int)
    (point : Bool × List Int × List Int × Unit) (finite : Bool) (x u : List Int) (rest : Int)
    (base : Bool × List Int × List Int × Unit) : Prop :=
  ∀ (q : Nat) (F R : Int) (g : List Int) (_ : Fact q.Prime), algebra.1 = (q : Int) :: F :: R :: g →
    ∀ (K : Type) (_ : Field K) (_ : DecidableEq K)
      (s : Specialization q g algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 K),
      s.point finite x u + rest.toNat • s.point base.1 base.2.1 base.2.2.1 =
        n.toNat • s.point point.1 point.2.1 point.2.2.1

structure MultipleLoop (algebra : List Int × List Int × List Int × List Int × Unit) (n : Int)
    (start : Bool × List Int × List Int × Unit) (n_2 : Int)
    (accumulator point_2 : Bool × List Int × List Int × Unit) : Prop where
  nonnegative : 0 ≤ n_2
  total : specCurvePoint algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 accumulator.1 accumulator.2.1
    accumulator.2.2.1
  doubled : specCurvePoint algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 point_2.1 point_2.2.1 point_2.2.2.1
  semantic : Multiplied algebra n start accumulator.1 accumulator.2.1 accumulator.2.2.1 n_2 point_2

vjl_spec reciprocal
  requires specCurveAlgebra algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 ∧ specCoordinate algebra.1 d ∧
    Specs.coefficients (Specs.representative d) ≠ []
  ensures Reciprocal algebra.1 d result
vjl_spec add
  requires ((Specs.curve_algebra algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1) ∧ ((Specs.curve_point algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 left.1 left.2.1 left.2.2.1) ∧ (Specs.curve_point algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 right.1 right.2.1 right.2.2.1)))
  ensures (((result.1 = true)) → ((Specs.curve_point algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 result.2.1 result.2.2.1 result.2.2.2.1) ∧ (((¬((left.1 = true))) → (((result.2.1 = right.1)) ∧ (((result.2.2.1 = right.2.1)) ∧ ((result.2.2.2.1 = right.2.2.1))))) ∧ (¬(¬((left.1 = true))) → (((¬((right.1 = true))) → (((result.2.1 = left.1)) ∧ (((result.2.2.1 = left.2.1)) ∧ ((result.2.2.2.1 = left.2.2.1))))) ∧ (¬(¬((right.1 = true))) → (((((left.2.1 = right.2.1)) ∧ ((Specs.residue_negation.ok right.2.2.1) ∧ (left.2.2.1 = (Specs.residue_negation right.2.2.1)))) ∧ (¬((result.2.1 = true)))) ∨ (((¬((left.2.1 = right.2.1))) ∨ ((Specs.residue_negation.ok right.2.2.1) ∧ (¬(left.2.2.1 = (Specs.residue_negation right.2.2.1))))) ∧ ((((left.2.1 = right.2.1)) → (((result.2.1 = true)) ∧ (((left.2.2.1 = right.2.2.1)) ∧ (Specs.tangent algebra.2.1 algebra.2.2.2.1 left.2.1 left.2.2.1 result.2.2.1 result.2.2.2.1)))) ∧ (¬((left.2.1 = right.2.1)) → (((result.2.1 = true)) ∧ (Specs.chord algebra.2.2.2.1 left.2.1 left.2.2.1 right.2.1 right.2.2.1 result.2.2.1 result.2.2.2.1)))))))))))) ∧ (¬((result.1 = true)) → (Specs.proper_factor algebra.1 result.2.2.2.2.1)) ∧
    (¬result.1 = true → Refused algebra left right)
vjl_spec multiple
  requires specCurveAlgebra algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 ∧ n ≥ 0 ∧
    specCurvePoint algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 point.1 point.2.1 point.2.2.1
  ensures (result.1 = true →
      specCurvePoint algebra.1 algebra.2.1 algebra.2.2.1 algebra.2.2.2.1 result.2.1 result.2.2.1 result.2.2.2.1) ∧
    (¬result.1 = true → specProperFactor algebra.1 result.2.2.2.2.1) ∧
    (result.1 = true → Multiplied algebra n point result.2.1 result.2.2.1 result.2.2.2.1 0 point)
vjl_loop multiple.loop1
  invariant MultipleLoop algebra n point n_2 accumulator point_2
  decreasing n_2
vjl_program

end Schoof
