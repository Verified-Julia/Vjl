/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Binary64.Round.Accuracy
import Vjl.Model.IR

namespace Vjl.Binary64.Round

open Vjl

theorem branch_abs (n : Int) : (if n < 0 then -n else n) = |n| := by
  split_ifs with sign
  · exact (abs_of_neg sign).symm
  · exact (abs_of_nonneg (le_of_not_gt sign)).symm

def word (n e m : Int) : Int :=
  (if n < 0 then (signBit : Int) else 0) + (e * (fraction : Int) + m)

private theorem word_fits (n : Int) {code : Nat} (small : code < signBit) :
    IntTy.u64.InRange ((if n < 0 then (signBit : Int) else 0) + (code : Int)) := by
  have bound : (code : Int) < (signBit : Int) := by exact_mod_cast small
  change 0 ≤ _ ∧ _ ≤ 2 ^ 64 - 1
  split <;> dsimp [signBit] at * <;> constructor <;> lia

theorem Search.finish {n d u lo hi : Int} (search : Search n d u lo hi) (stop : ¬1 < hi - lo) :
    let m := mantissa u (d * 2 ^ lo.toNat)
    let bits := word n lo m
    IntTy.u64.InRange bits ∧ Binary64.ofBits bits.toNat.toUInt64 = rounded n d := by
  obtain ⟨positive, finite, rfl, bracket, place⟩ := search
  have ordered := bracket.ordered
  have adjacent : hi = lo + 1 := by lia
  subst hi
  rw [shift, dite_eq_right stop] at place
  let u := |n| * 2 ^ 1074
  let m := mantissa u (d * 2 ^ lo.toNat)
  let code := lo.toNat * fraction + m.toNat
  have scaled_nonneg : 0 ≤ u := mul_nonneg (abs_nonneg n) (pow_nonneg (by decide) _)
  have nonneg : 0 ≤ m := (mantissa_range scaled_nonneg (mul_pos positive (by positivity))).1
  have value : (code : Int) = lo * (fraction : Int) + m := by
    simp [code, Int.toNat_of_nonneg bracket.lower, Int.toNat_of_nonneg nonneg]
  have small : code < signBit := (digits positive finite bracket).finite.trans (by decide)
  change IntTy.u64.InRange (word n lo m) ∧ Binary64.ofBits (word n lo m).toNat.toUInt64 = rounded n d
  constructor
  · rw [word, ← value]
    exact word_fits n small
  · rw [rounded, ite_eq_right (not_le_of_gt finite)]
    dsimp only
    rw [← place, word, ← value]
    change Binary64.ofBits ((if n < 0 then (signBit : Int) else 0) + (code : Int)).toNat.toUInt64 =
      Binary64.pack (decide (n < 0)) code
    by_cases neg : n < 0
    · simp only [neg, ite_true, decide_true, Binary64.pack, ← Nat.cast_add, Int.toNat_natCast]
      rfl
    · simp [neg, Binary64.pack]

end Vjl.Binary64.Round
