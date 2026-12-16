/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.RoundQuotient
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic
namespace RoundQuotient

theorem nearest_nonneg (A B q : Int) (positive : 0 < B) (quotient : q = (2 * A + B) / (2 * B)) :
    -B < 2 * (q * B - A) ∧ 2 * (q * B - A) ≤ B := by
  have split := Int.emod_add_mul_ediv (2 * A + B) (2 * B)
  have low := Int.emod_nonneg (2 * A + B) (show 2 * B ≠ 0 by lia)
  have high := Int.emod_lt_of_pos (2 * A + B) (show 0 < 2 * B by lia)
  rw [← quotient] at split
  constructor <;> lia

theorem nearest_ties_away (a b q : Int) (nonzero : b ≠ 0)
    (quotient : q = (2 * (if a < 0 then -a else a) + (if b < 0 then -b else b)).fdiv
      (2 * (if b < 0 then -b else b))) :
    let r := ((if a > 0 then 1 else if a < 0 then -1 else 0) *
      (if b > 0 then 1 else if b < 0 then -1 else 0)) * q
    ((2 * if r * b - a < 0 then -(r * b - a) else r * b - a) ≤ if b < 0 then -b else b) ∧
    (((2 * if r * b - a < 0 then -(r * b - a) else r * b - a) < if b < 0 then -b else b) ∨
      (if r * b < 0 then -(r * b) else r * b) > if a < 0 then -a else a) := by
  intro r
  have divisor : 0 < (if b < 0 then -b else b) := by split <;> lia
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by lia)] at quotient
  have bounds := nearest_nonneg _ _ q divisor quotient
  have value : r = ((if a > 0 then 1 else if a < 0 then -1 else 0) *
      (if b > 0 then 1 else if b < 0 then -1 else 0)) * q := rfl
  clear_value r
  clear quotient
  have positive_a : a > 0 ↔ ¬a < 0 ∧ ¬a = 0 := by lia
  have positive_b : b > 0 ↔ ¬b < 0 := by lia
  by_cases negative_b : b < 0 <;> by_cases negative_a : a < 0 <;> by_cases zero_a : a = 0 <;>
    (simp only [positive_a, positive_b, negative_b, negative_a, zero_a, ite_true, ite_false,
      not_true_eq_false, not_false_eq_true, and_self, false_and, Int.one_mul, Int.mul_one,
      Int.neg_mul, Int.mul_neg, Int.neg_neg] at bounds value ⊢
     rw [value]
     try simp only [Int.neg_mul, Int.neg_neg]
     generalize q * b = p at *
     lia)

vjl_program
theorem verified : Claims := by
  vjl_verify
  case «round_quotient.entry.post(res).1» =>
    subst_vars
    exact (nearest_ties_away a b _ pre rfl).1
  case «round_quotient.entry.post(res).2» =>
    subst_vars
    exact (nearest_ties_away a b _ pre rfl).2
end RoundQuotient
