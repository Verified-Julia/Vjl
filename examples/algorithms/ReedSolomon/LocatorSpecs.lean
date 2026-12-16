/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Polynomial
import ReedSolomon.BerlekampMassey
import ReedSolomon.Sugiyama

open Polynomial Vjl Vjl.Logic

noncomputable section

namespace ReedSolomon

def LocatorInput (syndromes : List Int) : Prop :=
  syndromes.length ≤ 254 ∧ syndromes.length % 2 = 0

structure LocatorResult (syndromes locator : List Int) : Prop where
  normalized : Canonical locator
  size : locator.length ≤ syndromes.length + 1
  correct : ∀ {k : ℕ} {answer : KeyPair GF256},
    LocatorSolution (bytePolynomial syndromes) syndromes.length k answer →
    2 * k ≤ syndromes.length → bytePolynomial locator = answer.locator

structure BMLoop (s : List Int) (n shift span den : Int) (previous locator : List Int)
    (count : Int) : Prop where
  input : LocatorInput s
  count_eq : count = s.length
  index_lo : 0 ≤ n
  index_hi : n ≤ count
  span_lo : 0 ≤ span
  span_hi : span ≤ n
  shift_lo : 1 ≤ shift
  shift_hi : shift ≤ n + 1
  previous_size : (previous.length : Int) ≤ n + 1
  canonical : Canonical locator
  state : ∃ u v : GF256[X], BMInvariant (bytePolynomial s) n.toNat span.toNat
    ⟨bytePolynomial locator, u⟩ ⟨X ^ shift.toNat * bytePolynomial previous, v⟩ (ofInt den)

def bytePair (loc rem : List Int) : KeyPair GF256 := ⟨bytePolynomial loc, bytePolynomial rem⟩

structure EuclidLoop (s locator upper_locator remainder upper : List Int) (radius : Int) : Prop where
  input : LocatorInput s
  radius_pos : 0 < radius
  count_eq : s.length = 2 * radius.toNat
  upper_nonempty : upper ≠ []
  lc : Canonical locator
  uc : Canonical upper_locator
  rc : Canonical remainder
  ac : Canonical upper
  state : EuclidInvariant (bytePolynomial s) s.length radius.toNat (bytePair upper_locator upper)
    (bytePair locator remainder)

vjl_spec rs_bm_locator
  requires LocatorInput syndromes
  ensures LocatorResult syndromes result

vjl_loop rs_bm_locator.loop1
  invariant BMLoop syndromes n shift span previous_discrepancy previous locator count
  decreasing count - n

vjl_spec rs_sugiyama_locator
  requires LocatorInput syndromes
  ensures LocatorResult syndromes result

vjl_loop rs_sugiyama_locator.loop1
  invariant EuclidLoop syndromes locator upper_locator remainder upper radius
  decreasing (upper.length : Int) + remainder.length

end ReedSolomon
