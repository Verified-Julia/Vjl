/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.CodeMath
import ReedSolomon.ForneySpecs
import ReedSolomon.Words

open Polynomial Vjl
open scoped BigOperators

namespace ReedSolomon

private theorem codeword_refutes {x : List Int} {k : Int} :
    Specs.rs_codeword.f x k ↔ ¬ Specs.rs_codeword x k := by
  rw [← Specs.rs_codeword.eval_Refutes, ← Specs.rs_codeword.eval_Holds]
  apply Contract.Outcome.refutes_total
  apply (Specs.rs_codeword.eval_defined ..).mpr
  intro j _ _
  exact evalFrom_defined _ _ 1 (by decide)

theorem corrects_iff_words (received out : List Int) (k : Int) :
    Specs.rs_corrects received k out ↔
      ∀ x, ByteWord x → x.length = received.length → Specs.rs_codeword x k →
        (2 : Int) * (errorSupport received x).card ≤ received.length - k → out = x := by
  constructor
  · intro contract x bytes len code near
    obtain ⟨encoded, roundtrip⟩ := candidate_covers bytes
    rw [len] at encoded roundtrip
    have result := contract (packWord x) (by simpa using encoded)
    rw [roundtrip] at result
    rcases result with refuted | ⟨_, far | ⟨_, equality⟩⟩
    · exact (codeword_refutes.mp refuted code).elim
    · rw [distance_eq_card len] at far
      exact (not_lt_of_ge near far.2).elim
    · exact equality
  · intro restore u _
    let x := Specs.rs_word u received.length
    have bytes : ByteWord x := candidate_bytes u _
    have len : x.length = received.length := candidate_length u _
    change Specs.rs_restores x received out k
    by_cases code : Specs.rs_codeword x k
    · refine Or.inr ⟨code, ?_⟩
      rw [distance_eq_card len]
      by_cases far : (2 : Int) * (errorSupport received x).card > received.length - k
      · exact Or.inl ⟨distance_defined len, far⟩
      · exact Or.inr ⟨⟨distance_defined len, far⟩, restore x bytes len code (le_of_not_gt far)⟩
    · exact Or.inl (codeword_refutes.mpr code)

private theorem bytePolynomial_eval_sum (xs : List Int) {n : Nat} (len : xs.length = n)
    (z : GF256) : (bytePolynomial xs).eval z = ∑ i : Fin n, ofInt (xs.getD i.val 0) * z ^ i.val := by
  subst n
  unfold bytePolynomial
  rw [ofFn_eq_sum_monomial, eval_finsetSum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eval_monomial, List.getD_eq_getElem _ _ i.isLt]
  rfl

theorem syndrome_from_codeword {received x s : List Int} {k : Int} (hs : Syndromes received k s)
    (dimension : 1 ≤ k ∧ k ≤ received.length) (len : x.length = received.length)
    (code : Specs.rs_codeword x k) :
    bytePolynomial s = errorSyndrome (errorSupport received x) rsPoint (errorAmplitude received x) s.length := by
  apply Polynomial.ext
  intro j
  rw [errorSyndrome_coeff]
  split <;> rename_i hj
  · have high := hs.size
    have root := codeword_root code (Nat.succ_pos j) (show (↑(j + 1) : Int) ≤ x.length-k by lia)
    rw [hs.value _ hj, ← sub_zero ((bytePolynomial received).eval _), ← root,
      bytePolynomial_eval_sum received rfl, bytePolynomial_eval_sum x len, ← Finset.sum_sub_distrib,
      errorSupport, Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro i _
    have powers : (alpha ^ (j+1)) ^ i.val = (rsPoint i) ^ (j+1) := by
      simp only [rsPoint, ← pow_mul, Nat.mul_comm]
    by_cases equal : received.getD i.val 0 = x.getD i.val 0
    · rw [if_neg (not_not_intro equal), equal, sub_self]
    · rw [if_pos equal, errorAmplitude, sub_mul, powers]
  · exact coeff_eq_zero_of_degree_lt ((bytePolynomial_degree_lt s).trans_le (WithBot.coe_le_coe.mpr (by lia)))

theorem corrects_of_repair {received s locator out : List Int} {k : Int}
    (dimension : 1 ≤ k ∧ k ≤ received.length) (syndrome : Syndromes received k s)
    (located : LocatesErrors received s locator) (repaired : RepairsErrors received s locator out) :
    Specs.rs_corrects received k out := by
  apply (corrects_iff_words ..).mpr
  intro x bytes len code near
  have enough : 2 * (errorSupport received x).card ≤ s.length := by
    rw [syndrome.size]
    lia
  have h := syndrome_from_codeword syndrome dimension len code
  exact repaired x bytes len enough h (located x bytes len enough h)

theorem forneyRepairs {received s locator out : List Int} (typed : ByteWord received)
    (length_le : received.length ≤ 255) (size : out.length = received.length)
    (values : ∀ j < received.length, out.getD j 0 = toInt (forneyValue received s locator j)) :
    RepairsErrors received s locator out := by
  intro x bytes len enough observed located
  apply eq_of_error_values bytes len size
  all_goals
    intro i member
    rw [values _ i.isLt, forneyValue_correct _ _ length_le (by lia) observed located]
  · rw [if_pos member]
  · rw [if_neg member]
    exact toInt_ofInt (byteWord_getD typed _)

end ReedSolomon
