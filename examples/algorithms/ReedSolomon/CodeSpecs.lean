/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.PolynomialModel
import ReedSolomon.Field

open Polynomial Vjl Vjl.Logic

noncomputable section

namespace ReedSolomon

structure Syndromes (received : List Int) (k : Int) (s : List Int) : Prop where
  size : s.length = 2 * ((received.length - k.toNat) / 2)
  value : ∀ j < s.length, (bytePolynomial s).coeff j =
    (bytePolynomial received).eval (alpha ^ (j + 1))

structure HornerLoop (word : List Int) (point i value : Int) : Prop where
  lower : 0 ≤ i
  upper : i ≤ word.length
  suffix : value = toInt ((bytePolynomial (word.drop i.toNat)).eval (ofInt point))

structure SyndromeLoop (received : List Int) (k count j point : Int) (s : List Int) : Prop where
  dimension : 1 ≤ k ∧ k ≤ received.length
  length_le : received.length ≤ 255
  count_eq : count = 2 * ((received.length : Int) - k).tdiv 2
  size : (s.length : Int) = count
  lower : 0 ≤ j
  upper : j ≤ count
  point_eq : point = toInt (alpha ^ j.toNat)
  evaluated : ∀ l < j.toNat, (bytePolynomial s).coeff l =
    (bytePolynomial received).eval (alpha ^ (l + 1))

vjl_spec rs_eval
  ensures result = toInt ((bytePolynomial word).eval (ofInt point))

vjl_loop rs_eval.loop1
  invariant HornerLoop word point i value
  decreasing i

vjl_spec rs_syndromes returns fresh
  requires 1 ≤ k ∧ k ≤ received.length ∧ received.length ≤ 255
  ensures Syndromes received k result

vjl_loop rs_syndromes.loop1 fresh syndromes
  invariant SyndromeLoop received k count j point syndromes
  decreasing count - j

end ReedSolomon
