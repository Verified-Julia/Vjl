/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Bitwise
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace Orbmod2.Packing

def pack (n : Nat) (coordinate : Nat → Bool) : Nat :=
  ∑ i ∈ Finset.range n, (coordinate i).toNat * 2^i

theorem pack_lt (n : Nat) (coordinate : Nat → Bool) : pack n coordinate < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    unfold pack at *
    rw [Finset.sum_range_succ, Nat.pow_succ]
    cases coordinate n <;> simp only [Bool.toNat_false, Bool.toNat_true, Nat.one_mul, Nat.zero_mul] <;> lia

theorem pack_succ (n : Nat) (coordinate : Nat → Bool) :
    pack (n + 1) coordinate = pack n coordinate ||| ((coordinate n).toNat <<< n) := by
  rw [Nat.shiftLeft_eq, show pack (n+1) coordinate =
      pack n coordinate + (coordinate n).toNat * 2^n from Finset.sum_range_succ ..]
  cases coordinate n
  · simp
  · simp [Nat.or_two_pow_eq_add_of_lt (pack_lt n coordinate)]

theorem pack_bit (n : Nat) (coordinate : Nat → Bool) (i : Nat) :
    (pack n coordinate).testBit i = if i < n then coordinate i else false := by
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack_succ, Nat.testBit_or, ih]
    by_cases hi : i = n
    · subst i; cases coordinate n <;> simp [Nat.shiftLeft_eq]
    · cases coordinate n <;> simp [Nat.shiftLeft_eq, Ne.symm hi,
        show (i < n + 1) ↔ i < n by lia]

def odd (z : Int) : Bool := decide (z % 2 = 1)

theorem onesIn_sum (w x : Nat) : Vjl.onesIn w x =
    ∑ i ∈ Finset.range w, (x.testBit i).toNat := by
  induction w generalizing x with
  | zero => simp [Vjl.onesIn]
  | succ w ih =>
    rw [Vjl.onesIn, ih, Finset.sum_range_succ']
    simp only [Nat.testBit_div_two]
    rw [Nat.add_comm, Nat.toNat_testBit x 0]
    simp

theorem column_parity {n w : Nat} (fits : n ≤ w) (x : Nat) (entry : Nat → Int) :
    (Vjl.onesIn w (pack n (fun i => odd (entry i)) &&& x) : Int) % 2 =
    (∑ i ∈ Finset.range n, ((x.testBit i).toNat : Int) * entry i) % 2 := by
  let col := pack n (fun i => odd (entry i))
  have count : Vjl.onesIn w (col &&& x) =
      ∑ i ∈ Finset.range n, ((x.testBit i) && odd (entry i)).toNat := by
    rw [onesIn_sum]
    symm
    calc
      _ = ∑ i ∈ Finset.range n, ((col &&& x).testBit i).toNat := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [col, pack_bit, Finset.mem_range.mp hi, Bool.and_comm]
      _ = _ := Finset.sum_subset (Finset.range_mono fits) (by
        intro i _ hi
        simp [col, pack_bit, show ¬i < n from fun h => hi (Finset.mem_range.mpr h)])
  change (Vjl.onesIn w (col &&& x) : Int) % 2 = _
  rw [count, Nat.cast_sum]
  apply Int.ModEq.sum
  intro i _
  rcases (entry i).emod_two_eq with even | oddEntry <;>
    cases h : x.testBit i <;> simp [Int.ModEq, odd, *]

end Orbmod2.Packing
