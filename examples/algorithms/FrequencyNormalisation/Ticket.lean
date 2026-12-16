/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Positivity

open Vjl Vjl.Logic Finset

namespace FrequencyNormalisation

abbrev Ticket := Int × Int × Int × Int × Unit

namespace Ticket

abbrev row (t : Ticket) := t.1
abbrev level (t : Ticket) := t.2.1
abbrev numerator (t : Ticket) := t.2.2.1
abbrev denominator (t : Ticket) := t.2.2.2.1

def valid (t : Ticket) : Prop := 0 < denominator t

def key (t : Ticket) : ℚ ×ₗ (Int ×ₗ Int) :=
  toLex ((numerator t : ℚ) / denominator t, toLex (row t, level t))

theorem key_lt_iff {a b : Ticket} (ha : valid a) (hb : valid b) :
    key a < key b ↔
      numerator a * denominator b < numerator b * denominator a ∨
      numerator a * denominator b = numerator b * denominator a ∧
      (row a < row b ∨ row a = row b ∧ level a < level b) := by
  have za : (0 : ℚ) < denominator a := by exact_mod_cast ha
  have zb : (0 : ℚ) < denominator b := by exact_mod_cast hb
  simp only [key, Prod.Lex.toLex_lt_toLex, div_lt_div_iff₀ za zb, div_eq_div_iff za.ne' zb.ne']
  norm_cast

def least (a b : Ticket) := minOn key b a
def greatest (a b : Ticket) := maxOn key a b

theorem key_least (a b : Ticket) : key (least a b) = min (key b) (key a) := min_apply.symm
theorem key_greatest (a b : Ticket) : key (greatest a b) = max (key a) (key b) := max_apply.symm

def median5 (a b c d e : Ticket) :=
  let x := greatest (least a b) (least c d)
  let y := least (greatest a b) (greatest c d)
  greatest (least x y) (least e (greatest x y))

theorem median5_of {P : Ticket → Prop} {a b c d e : Ticket}
    (ha : P a) (hb : P b) (hc : P c) (hd : P d) (he : P e) : P (median5 a b c d e) := by
  have pick {x y z : Ticket} (either : z = x ∨ z = y) (hx : P x) (hy : P y) : P z := by
    rcases either with rfl | rfl <;> assumption
  have small {x y : Ticket} (hx : P x) (hy : P y) : P (least x y) := pick minOn_eq_or hy hx
  have large {x y : Ticket} (hx : P x) (hy : P y) : P (greatest x y) := pick maxOn_eq_or hx hy
  unfold median5
  repeat' first | assumption | apply small | apply large

def below (xs : List Ticket) (p : Ticket) := xs.filter fun t => decide (key t < key p)
def above (xs : List Ticket) (p : Ticket) := xs.filter fun t => decide (key p < key t)
def through (xs : List Ticket) (p : Ticket) := xs.filter fun t => decide (key t ≤ key p)

structure Ranked (xs : List Ticket) (rank : Int) (p : Ticket) : Prop where
  member : p ∈ xs
  below_lt : ((below xs p).length : Int) < rank
  rank_le : rank ≤ ((through xs p).length : Int)

theorem through_add_above (xs : List Ticket) (p : Ticket) :
    (through xs p).length + (above xs p).length = xs.length := by
  simpa [through, above, List.countP_eq_length_filter] using
    (List.length_eq_countP_add_countP (l := xs) (fun t => decide (key t ≤ key p))).symm

theorem upper_offset (xs : List Ticket) (p : Ticket) :
    (xs.length : Int) - (above xs p).length = (through xs p).length := by
  have h := through_add_above xs p
  lia

theorem lower_counts {p q : Ticket} (h : key q < key p) (xs : List Ticket) :
    below (below xs p) q = below xs q ∧ through (below xs p) q = through xs q := by
  constructor <;> simp only [below, through, List.filter_filter] <;> apply List.filter_congr <;>
    intro t _ <;> apply Bool.eq_iff_iff.mpr <;> simp only [Bool.and_eq_true, decide_eq_true_eq] <;>
    exact and_iff_left_of_imp (by order)

theorem upper_counts {p q : Ticket} (h : key p < key q) (xs : List Ticket) :
    (below xs q).length = (through xs p).length + (below (above xs p) q).length ∧
    (through xs q).length = (through xs p).length + (through (above xs p) q).length := by
  induction xs with
  | nil => exact ⟨rfl, rfl⟩
  | cons a xs ih =>
    by_cases ha : key p < key a
    · by_cases hl : key a < key q <;> by_cases he : key a ≤ key q <;>
        simp [below, through, above, ha, not_le_of_gt ha, hl, he] at ih ⊢ <;> lia
    · have le := le_of_not_gt ha
      have hq := lt_of_le_of_lt le h
      simp [below, through, above, ha, le, hq, hq.le] at ih ⊢
      lia

theorem ranked_lower {xs : List Ticket} {rank : Int} {p q : Ticket}
    (h : Ranked (below xs p) rank q) : Ranked xs rank q := by
  obtain ⟨mem, lt⟩ := List.mem_filter.mp h.member
  have counts := lower_counts (of_decide_eq_true lt) xs
  exact ⟨mem, counts.1 ▸ h.below_lt, counts.2 ▸ h.rank_le⟩

theorem ranked_upper {xs : List Ticket} {rank : Int} {p q : Ticket}
    (h : Ranked (above xs p) (rank - ((xs.length : Int) - (above xs p).length)) q) : Ranked xs rank q := by
  rw [upper_offset] at h
  obtain ⟨mem, lt⟩ := List.mem_filter.mp h.member
  have counts := upper_counts (of_decide_eq_true lt) xs
  have lo := h.below_lt
  have hi := h.rank_le
  refine ⟨mem, ?_, ?_⟩ <;> lia

end Ticket

section ComparisonBound

open Ticket

def countSide (xs : List Ticket) (p : Ticket) (upper : Bool) : Nat :=
  (xs.filter fun t => if upper then decide (key p ≤ key t) else decide (key t ≤ key p)).length

def MedianBalance (xs ms : List Ticket) : Prop :=
  ∀ p upper, 3 * countSide ms p upper ≤ countSide xs p upper

def BalancedSplit (xs : List Ticket) (p : Ticket) : Prop :=
  (below xs p).length + 3 * (xs.length / 5 / 2) ≤ xs.length ∧
  (above xs p).length + 3 * (xs.length / 5 / 2) ≤ xs.length

private theorem block_balance (a b c d e : Ticket) : MedianBalance [a,b,c,d,e] [median5 a b c d e] := by
  intro p upper
  cases upper <;> simp only [countSide, Bool.false_eq_true, ite_false, ite_true, ← List.countP_eq_length_filter,
    List.countP_cons, List.countP_nil, median5, key_greatest, key_least, max_le_iff, min_le_iff, le_max_iff, le_min_iff]
  · by_cases ha : key a ≤ key p <;> by_cases hb : key b ≤ key p <;> by_cases hc : key c ≤ key p <;>
      by_cases hd : key d ≤ key p <;> by_cases he : key e ≤ key p <;>
      simp [*]
  · by_cases ha : key p ≤ key a <;> by_cases hb : key p ≤ key b <;> by_cases hc : key p ≤ key c <;>
      by_cases hd : key p ≤ key d <;> by_cases he : key p ≤ key e <;>
      simp [*]

private theorem countSide_append (xs ys : List Ticket) (p : Ticket) (upper : Bool) :
    countSide (xs ++ ys) p upper = countSide xs p upper + countSide ys p upper := by
  simp [countSide]

theorem balance_empty : MedianBalance [] [] := by intro p upper; rfl

theorem balance_five {xs ms : List Ticket} (h : MedianBalance xs ms) (a b c d e : Ticket) :
    MedianBalance (xs ++ [a,b,c,d,e]) (ms ++ [median5 a b c d e]) := by
  intro p upper
  rw [countSide_append, countSide_append, Nat.mul_add]
  exact Nat.add_le_add (h p upper) (block_balance a b c d e p upper)

theorem balance_prefix {xs ms : List Ticket} (i : Nat) (h : MedianBalance (xs.take i) ms) :
    MedianBalance xs ms := by
  intro p upper
  have old := h p upper
  have size := countSide_append (xs.take i) (xs.drop i) p upper
  rw [List.take_append_drop] at size
  lia

theorem take_five (xs : List Ticket) (i : Int) (lo : 0 ≤ i) (hi : i + 5 ≤ xs.length) :
    xs.take (i + 5).toNat = xs.take i.toNat ++ [xs⟦i+1⟧, xs⟦i+2⟧, xs⟦i+3⟧, xs⟦i+4⟧, xs⟦i+5⟧] := by
  rw [show (i+5).toNat = i.toNat + 5 by lia, List.take_add]
  congr 1
  apply List.ext_getElem (by simp; lia)
  intro k hk hk'
  have bound : k < 5 := by simpa using hk'
  interval_cases k <;> simp (disch := lia) [idx, List.getD_eq_getElem?_getD] <;> congr 1 <;> lia

private theorem strict_complement (xs : List Ticket) (p : Ticket) :
    (below xs p).length + countSide xs p true = xs.length := by
  simpa [below, countSide, List.countP_eq_length_filter] using
    (List.length_eq_countP_add_countP (l := xs) (fun t => decide (key t < key p))).symm

theorem balanced_groups {xs ms : List Ticket} {p : Ticket} (groups : ms.length = xs.length / 5)
    (balance : MedianBalance xs ms) (ranked : Ranked ms (((ms.length : Int)+1).tdiv 2) p) : BalancedSplit xs p := by
  have lower := balance p false
  have upper := balance p true
  have c1 := strict_complement ms p
  have c2 := strict_complement xs p
  have c3 := through_add_above xs p
  have kth := ranked.rank_le
  have before := ranked.below_lt
  rw [Int.tdiv_eq_ediv_of_nonneg (by positivity)] at kth before
  change 3 * (through ms p).length ≤ (through xs p).length at lower
  constructor <;> lia

theorem small_split {xs : List Ticket} (p : Ticket) (small : xs.length < 5) : BalancedSplit xs p := by
  have groups : xs.length / 5 = 0 := by lia
  constructor <;> simp only [groups, Nat.zero_div, Nat.mul_zero, Nat.add_zero] <;> exact List.length_filter_le ..

end ComparisonBound

end FrequencyNormalisation
