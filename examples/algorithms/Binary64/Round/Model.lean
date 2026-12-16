/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Float64
import Mathlib.Tactic

namespace Vjl.Binary64.Round

open Vjl

abbrev fraction : Nat := 2 ^ 52
abbrev signBit : Nat := 2 ^ 63
abbrev overflow : Int := 2 ^ 1024 - 2 ^ 970

def midpoint (lo hi : Int) : Int := lo + (hi - lo).tdiv 2

def shift (scaled den lo hi : Int) : Int :=
  if _wide : 1 < hi - lo then
    let mid := midpoint lo hi
    if den * 2 ^ (52 + mid).toNat ≤ scaled then shift scaled den mid hi
    else shift scaled den lo mid
  else lo
termination_by (hi - lo).toNat
decreasing_by all_goals simp only [midpoint, Int.tdiv_eq_ediv_of_nonneg (by lia : 0 ≤ hi - lo)]; lia

def mantissa (u d : Int) : Int :=
  let q := u.fdiv d
  let r := 2 * u.fmod d
  if d < r ∨ (r = d ∧ q.fmod 2 = 1) then q + 1 else q

def rounded (n d : Int) : Binary64 :=
  if d * overflow ≤ |n| then .infinity (decide (n < 0))
  else
    let u := |n| * 2 ^ 1074
    let e := shift u d 0 2046
    let m := mantissa u (d * 2 ^ e.toNat)
    .pack (decide (n < 0)) (e.toNat * fraction + m.toNat)

structure Bracket (u d lo hi : Int) : Prop where
  lower : 0 ≤ lo
  ordered : lo < hi
  upper : hi ≤ 2046
  below : lo = 0 ∨ d * 2 ^ (52 + lo).toNat ≤ u
  above : u < d * 2 ^ (52 + hi).toNat

private theorem midpoint_inside {lo hi : Int} (wide : 1 < hi - lo) : lo < midpoint lo hi ∧ midpoint lo hi < hi := by
  simp only [midpoint, Int.tdiv_eq_ediv_of_nonneg (by lia : 0 ≤ hi - lo)]
  constructor <;> lia

theorem shift_brackets {u d lo hi : Int} (bracket : Bracket u d lo hi) :
    let e := shift u d lo hi
    Bracket u d e (e + 1) := by
  rw [shift]
  split_ifs with wide
  · have mid := midpoint_inside wide
    dsimp only
    split_ifs with small
    · exact shift_brackets ⟨bracket.lower.trans mid.1.le, mid.2, bracket.upper, Or.inr small, bracket.above⟩
    · exact shift_brackets ⟨bracket.lower, mid.1, mid.2.le.trans bracket.upper, bracket.below, lt_of_not_ge small⟩
  · have ordered := bracket.ordered
    have eq : hi = lo + 1 := by lia
    simpa [eq] using bracket
termination_by (hi - lo).toNat
decreasing_by all_goals have := midpoint_inside (lo := lo) (hi := hi) (by assumption); lia

theorem mantissa_error {u d : Int} (hd : 0 < d) : |2 * (mantissa u d * d - u)| ≤ d := by
  have rem := Int.emod_nonneg u hd.ne'
  have rem_lt := Int.emod_lt_of_pos u hd
  have parts := Int.emod_add_ediv_mul u d
  simp only [mantissa, Int.fdiv_eq_ediv_of_nonneg _ hd.le, Int.fmod_eq_emod_of_nonneg _ hd.le]
  split <;> simp only [Int.add_mul, one_mul, abs_le] <;> constructor <;> lia

theorem mantissa_range {u d : Int} (hu : 0 ≤ u) (hd : 0 < d) :
    0 ≤ mantissa u d ∧ u / d ≤ mantissa u d ∧ mantissa u d ≤ u / d + 1 := by
  have qpos := Int.ediv_nonneg hu hd.le
  simp only [mantissa, Int.fdiv_eq_ediv_of_nonneg _ hd.le]
  split <;> lia

end Vjl.Binary64.Round
