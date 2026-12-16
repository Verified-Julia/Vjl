/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Binary64.Round.Encoding
import Vjl.Proof.Float64
import Binary64.RoundingBound

namespace Vjl.Binary64.Round

open Vjl

structure Search (n d u lo hi : Int) : Prop where
  positive : 0 < d
  finite : |n| < d * overflow
  scaled_eq : u = |n| * 2 ^ 1074
  bounds : Bracket u d lo hi
  place : shift u d lo hi = shift u d 0 2046

private theorem initial_bracket {n d : Int} (hd : 0 < d) (finite : |n| < d * overflow) :
    Bracket (|n| * 2 ^ 1074) d 0 2046 := by
  refine ⟨le_rfl, by decide, le_rfl, Or.inl rfl, ?_⟩
  have high : overflow * (2 : Int)^1074 < 2 ^ (52 + 2046 : Nat) := by decide +kernel
  calc |n| * 2 ^ 1074 < (d * overflow) * 2 ^ 1074 := mul_lt_mul_of_pos_right finite (by positivity)
    _ = d * (overflow * 2 ^ 1074) := mul_assoc ..
    _ < _ := mul_lt_mul_of_pos_left high hd

structure Digits (n d : Int) (e m : Nat) : Prop where
  shift_le : e ≤ 2045
  fits : m ≤ 2 * fraction
  normal : e = 0 ∨ fraction ≤ m
  finite : e * fraction + m < 2047 * fraction
  distance : |2 * ((m : Int) * (d * 2^e) - |n| * 2^1074)| ≤ d * 2^e
  lower : e = 0 ∨ d * (2^52 * 2^e) ≤ |n| * 2^1074

theorem digits {n d e : Int} (hd : 0 < d) (finite : |n| < d * overflow)
    (bracket : Bracket (|n| * 2^1074) d e (e + 1)) :
    let m := mantissa (|n| * 2^1074) (d * 2^e.toNat)
    Digits n d e.toNat m.toNat := by
  let u := |n| * 2^1074
  let step := d * 2^e.toNat
  have step_pos : 0 < step := mul_pos hd (by positivity)
  have mrange := mantissa_range (u := u) (by dsimp [u]; positivity) step_pos
  let m := mantissa u step
  change 0 ≤ m ∧ u / step ≤ m ∧ m ≤ u / step + 1 at mrange
  have e0 := bracket.lower
  have e1 := bracket.upper
  have lower := bracket.below
  have upper := bracket.above
  rw [show (52 + e).toNat = 52 + e.toNat by lia, pow_add] at lower
  rw [show (52 + (e + 1)).toNat = 53 + e.toNat by lia, pow_add] at upper
  have cap : u < 2^53 * step := by simpa [u, step, mul_left_comm, mul_assoc, mul_comm] using upper
  have mant_hi : m ≤ 2^53 := by have quot := (Int.ediv_lt_iff_lt_mul step_pos).mpr cap; lia
  have normalized : e = 0 ∨ 2^52 ≤ m := by
    rcases lower with hz | hl
    · exact Or.inl hz
    · have h : 2^52 * step ≤ u := by simpa [step, u, mul_left_comm, mul_assoc, mul_comm] using hl
      exact Or.inr (((Int.le_ediv_iff_mul_le step_pos).mpr h).trans mrange.2.1)
  have error := mantissa_error (u := u) step_pos
  change |2 * (m * step - u)| ≤ step at error
  have final : e.toNat * fraction + m.toNat < 2047 * fraction := by
    by_cases edge : e = 2045
    · subst e
      have last : m < 2^53 := by
        by_contra! h
        have eq : m = 2^53 := le_antisymm mant_hi h
        have hcap : 2 * u < (2 * 2^53 - 1) * step := by
          calc 2 * u = |n| * (2 * 2^1074) := by dsimp [u]; ring
            _ < (d * overflow) * (2 * 2^1074) := mul_lt_mul_of_pos_right finite (by positivity)
            _ = (2 * 2^53 - 1) * step := by
              have constant : overflow * (2 * 2^1074) = (2 * 2^53 - 1) * 2^(2045 : Nat) := by decide +kernel
              rw [mul_assoc, constant]
              change d * ((2 * 2^53 - 1) * 2^(2045 : Nat)) = (2 * 2^53 - 1) * (d * 2^(2045 : Nat))
              exact mul_left_comm ..
        rw [eq] at error
        have := (abs_le.mp error).2
        linarith
      dsimp [fraction]
      lia
    · dsimp [fraction]; lia
  refine ⟨by lia, by dsimp [fraction]; lia, ?_, final, ?_, ?_⟩
  · rcases normalized with h | h <;> dsimp [fraction] <;> lia
  · change |2 * ((m.toNat : Int) * step - u)| ≤ step
    rwa [Int.toNat_of_nonneg mrange.1]
  · rcases lower with h | h
    · exact Or.inl (by lia)
    · exact Or.inr h

set_option maxRecDepth 16384 in
private theorem relative_rounding {n d : Int} {e m : Nat} (hd : 0 < d) (digits : Digits n d e m) :
    |((m : ℝ) * 2^e / 2^1074) - |(n : ℝ)| / d| ≤ (|(n : ℝ)| / d) / 2^53 + 1 / 2^1075 := by
  have hd' : 0 < (d : ℝ) := by exact_mod_cast hd
  let s : ℝ := 2 ^ e
  let M : ℝ := 2 ^ (1074 : Nat)
  have hM : 0 < M := by dsimp [M]; positivity
  have hs : 0 < s := by dsimp [s]; positivity
  have err : |2 * ((m : ℝ) * ((d : ℝ) * s) - |(n : ℝ)| * M)| ≤ (d : ℝ) * s := by
    dsimp [s, M]; exact_mod_cast digits.distance
  have quantum : |(m : ℝ) * s / M - |(n : ℝ)| / d| ≤ s / (2 * M) := by
    obtain ⟨left, right⟩ := abs_le.mp err
    rw [abs_le]
    constructor <;> field_simp [hd'.ne', hM.ne'] <;> nlinarith only [left, right]
  apply quantum.trans
  have double : (2 : ℝ)^1075 = 2 * M := by dsimp [M]; rw [show 1075 = 1074 + 1 by decide, pow_succ, mul_comm]
  rw [double]
  rcases digits.lower with hz | hl
  · simp [s, hz]; positivity
  · have lower : (d : ℝ) * (2^52 * s) ≤ |(n : ℝ)| * M := by dsimp [s, M]; exact_mod_cast hl
    have rel : s / (2*M) ≤ (|(n : ℝ)| / d) / 2^53 := by
      field_simp [hd'.ne', hM.ne']
      nlinarith only [lower]
    exact le_trans rel (le_add_of_nonneg_right (by positivity))

theorem ratio_below_overflow {n d : Int} (hd : 0 < d) :
    |(n : ℝ) / d| < (overflow : ℝ) ↔ |n| < d * overflow := by
  have real_den : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [abs_div, abs_of_pos real_den, div_lt_iff₀ real_den, mul_comm (overflow : ℝ)]
  exact_mod_cast Iff.rfl

theorem ratio_negative_iff {n d : Int} (hd : 0 < d) : (n : ℝ) / d < 0 ↔ n < 0 := by
  have real_den : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [div_lt_iff₀ real_den, zero_mul, Int.cast_lt_zero]

set_option maxRecDepth 16384 in
theorem rounded_bound (n d : Int) (hd : 0 < d) :
    Binary64.RoundingBound ((n : ℝ) / d) (rounded n d) := by
  have dpos : 0 < (d : ℝ) := by exact_mod_cast hd
  rw [rounded]
  split_ifs with high
  · have infinity_fields (s : Bool) :
        (infinity s).isNaN = false ∧ (infinity s).isFinite = false ∧ (infinity s).sign = s := by
      cases s <;> decide
    obtain ⟨nan, inf, sign⟩ := infinity_fields (decide (n < 0))
    refine ⟨nan, ?_, ?_, ?_⟩
    · exact iff_of_false (by rw [inf]; decide)
        (fun below => (not_lt.mpr high) ((ratio_below_overflow hd).mp below))
    · simp [inf]
    · rw [Binary64.negative_iff_sign nan, sign, decide_eq_true_iff, ratio_negative_iff hd]
  · have finite := lt_of_not_ge high
    let u := |n| * 2^1074
    let e := shift u d 0 2046
    let m := mantissa u (d * 2^e.toNat)
    let v := Binary64.pack (decide (n < 0)) (e.toNat * fraction + m.toNat)
    change Binary64.RoundingBound ((n : ℝ) / d) v
    have bracket : Bracket u d e (e + 1) := shift_brackets (initial_bracket hd finite)
    have certified : Digits n d e.toNat m.toNat := digits hd finite bracket
    obtain ⟨hfin, hnan, sign, val⟩ := encoded_value (decide (n < 0)) certified.shift_le certified.fits certified.normal certified.finite
    refine ⟨hnan, iff_of_true hfin ((ratio_below_overflow hd).mpr finite), fun _ => ?_,
      (Binary64.negative_iff_sign hnan).trans (by rw [sign, decide_eq_true_iff, ratio_negative_iff hd])⟩
    have err := relative_rounding hd certified
    change |((Binary64.pack _ _).toRat : ℝ) - (n : ℝ)/d| ≤ _
    rw [val, Rat.cast_mul, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast, Rat.cast_pow, Rat.cast_pow, Rat.cast_ofNat]
    by_cases sn : n < 0
    · have neg : (n : ℝ) < 0 := by exact_mod_cast sn
      simp [sn, abs_div, abs_of_neg neg, abs_of_pos dpos] at err ⊢
      convert err using 1
      rw [← abs_neg]
      congr 1
      ring
    · have pos : 0 ≤ (n : ℝ) := by exact_mod_cast le_of_not_gt sn
      simpa [sn, abs_div, abs_of_nonneg pos, abs_of_pos dpos] using err

end Vjl.Binary64.Round
