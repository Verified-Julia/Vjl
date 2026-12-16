/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Words

open Vjl Vjl.Logic Polynomial

namespace ReedSolomon

noncomputable def forneyValue (received syndromes locator : List Int) (j : Nat) : GF256 :=
  let loc := bytePolynomial locator
  let eval := lowCoefficients (bytePolynomial syndromes * loc) syndromes.length
  forneyAt (ofInt (received.getD j 0)) ((alpha⁻¹) ^ j) loc eval loc.derivative


theorem forneyValue_correct {received syndromes locator : List Int}
    (support : Finset (Fin received.length)) (amplitude : Fin received.length → GF256)
    (length_le : received.length ≤ 255) (enough : support.card ≤ syndromes.length)
    (observed : bytePolynomial syndromes =
      errorSyndrome support rsPoint amplitude syndromes.length)
    (located : bytePolynomial locator = errorLocator support rsPoint)
    (i : Fin received.length) :
    forneyValue received syndromes locator i.val =
      if i ∈ support then ofInt (received.getD i.val 0) - amplitude i else ofInt (received.getD i.val 0) := by
  simpa only [forneyValue, located, observed, inv_pow, rsPoint] using
    forneyAt_correct support rsPoint amplitude enough (rsPoint_injective length_le)
      rsPoint_ne_zero i (ofInt (received.getD i.val 0))

structure EvaluatorLoop (syndromes locator evaluator : List Int) (k : Int) : Prop where
  bound : syndromes.length ≤ 255
  cursor : 0 ≤ k ∧ k ≤ syndromes.length
  size : evaluator.length = syndromes.length
  values : ∀ j < k.toNat, ofInt (evaluator.getD j 0) =
    (bytePolynomial syndromes * bytePolynomial locator).coeff j

structure DerivativeLoop (locator derivative : List Int) (k n : Int) : Prop where
  bound : locator.length ≤ 256
  n_eq : n = (locator.length - 1 : Nat)
  cursor : 1 ≤ k ∧ k ≤ n + 1
  size : derivative.length = locator.length - 1
  values : ∀ j < (k-1).toNat, ofInt (derivative.getD j 0) = (bytePolynomial locator).derivative.coeff j
  even_zero : ∀ j, (j+1) % 2 = 0 → derivative.getD j 0 = 0

structure ForneyLoop (received syndromes locator corrected evaluator derivative : List Int)
    (i z inverse_generator : Int) : Prop where
  word_bound : received.length ≤ 255
  cursor : 1 ≤ i ∧ i ≤ received.length + 1
  size : corrected.length = received.length
  evaluator_eq : bytePolynomial evaluator =
    lowCoefficients (bytePolynomial syndromes * bytePolynomial locator) syndromes.length
  derivative_eq : bytePolynomial derivative = (bytePolynomial locator).derivative
  generator_eq : ofInt inverse_generator = alpha⁻¹
  point_eq : ofInt z = (alpha⁻¹) ^ (i-1).toNat
  values : ∀ j < (i-1).toNat, corrected.getD j 0 = toInt (forneyValue received syndromes locator j)

vjl_spec rs_error_evaluator returns fresh
  requires syndromes.length ≤ 255
  ensures result.length = syndromes.length ∧ bytePolynomial result =
    lowCoefficients (bytePolynomial syndromes * bytePolynomial locator) syndromes.length

vjl_loop rs_error_evaluator.loop1
  invariant EvaluatorLoop syndromes locator evaluator k
  decreasing (syndromes.length : Int) - k

vjl_spec rs_locator_derivative returns fresh
  requires locator.length ≤ 256
  ensures result.length = locator.length - 1 ∧ bytePolynomial result = (bytePolynomial locator).derivative

vjl_loop rs_locator_derivative.loop1
  invariant DerivativeLoop locator derivative k n
  decreasing n + 1 - k

vjl_spec rs_forney_symbol
  ensures result = toInt (forneyAt (ofInt y) (ofInt z) (bytePolynomial locator)
    (bytePolynomial evaluator) (bytePolynomial derivative))

vjl_spec rs_forney_repair returns fresh
  requires received.length ≤ 255 ∧ syndromes.length ≤ 255 ∧ locator.length ≤ 256
  ensures result.length = received.length ∧
    ∀ j < received.length, result.getD j 0 = toInt (forneyValue received syndromes locator j)

vjl_loop rs_forney_repair.loop1 apart corrected evaluator corrected derivative
  invariant ForneyLoop received syndromes locator corrected evaluator derivative i z inverse_generator
  decreasing (received.length : Int) + 1 - i

end ReedSolomon
