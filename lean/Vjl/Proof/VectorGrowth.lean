/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Init.Data.Nat.Lemmas
import Vjl.Model.IR

namespace Vjl.ArrayGrowth

def bits (n : Nat) := if n = 0 then 0 else n.log2 + 1

def overallocation (n : Nat) := n + 3 * 2^(bits n * 7 / 8) + n/8

def nextCapacity (c : Nat) := max (c+1) (overallocation c)

def capacityAfter : Nat → Nat
  | 0 => 0
  | n+1 => nextCapacity (capacityAfter n)

private theorem bits_mono {a b : Nat} (le : a ≤ b) : bits a ≤ bits b := by
  by_cases az : a = 0
  · simp [bits, az]
  · have bz : b ≠ 0 := by lia
    have log := (Nat.le_log2 bz).mpr (Nat.le_trans (Nat.log2_self_le az) le)
    simp only [bits, ite_eq_right az, ite_eq_right bz]
    lia

theorem overallocation_mono {a b : Nat} (le : a ≤ b) : overallocation a ≤ overallocation b := by
  have exponent := Nat.div_le_div_right (c := 8) (Nat.mul_le_mul_right 7 (bits_mono le))
  have step := Nat.pow_le_pow_right (by decide : 0 < 2) exponent
  exact Nat.add_le_add (Nat.add_le_add le (Nat.mul_le_mul_left 3 step)) (Nat.div_le_div_right le)

abbrev wordMax : Nat := 2^63-1

def growEndFits (allocation offset capacity old delta : Nat) : Prop :=
  let newLength := old+delta
  newLength ≤ wordMax ∧ offset+newLength ≤ wordMax ∧
    (offset+newLength ≤ capacity ∨
      (5*newLength ≤ wordMax ∧ if offset > 5*newLength/4 then newLength/8+newLength ≤ capacity
                               else max (overallocation capacity) (offset+newLength) ≤ allocation))

theorem zero_delta {allocation offset capacity old : Nat} (valid : offset+old ≤ capacity) (width : capacity ≤ wordMax) :
    growEndFits allocation offset capacity old 0 :=
  ⟨by lia, by lia, Or.inl (by lia)⟩

theorem unknown_header {allocation backing limit offset capacity old delta : Nat}
    (valid : offset+old ≤ capacity) (cap : capacity ≤ backing)
    (arithmetic : 5*limit ≤ wordMax) (span : backing+delta ≤ wordMax) (length : old+delta ≤ limit)
    (required : limit+5*limit/4 ≤ allocation)
    (reserve : overallocation (limit+5*limit/4-1) ≤ allocation) :
    growEndFits allocation offset capacity old delta := by
  refine ⟨by lia, by lia, ?_⟩
  by_cases room : offset+(old+delta) ≤ capacity
  · exact Or.inl room
  refine Or.inr ⟨by lia, ?_⟩
  split
  · lia
  · apply Nat.max_le.mpr
    exact ⟨Nat.le_trans (overallocation_mono (by lia)) reserve, by lia⟩

theorem contiguous_header {allocation limit capacity old delta : Nat} (width : allocation ≤ wordMax)
    (arithmetic : 5*limit ≤ wordMax) (length : old+delta ≤ limit) (required : limit ≤ allocation)
    (reserve : overallocation (limit-1) ≤ allocation) : growEndFits allocation 0 capacity old delta := by
  refine ⟨by lia, by lia, ?_⟩
  by_cases room : old+delta ≤ capacity
  · exact Or.inl (by lia)
  refine Or.inr ⟨by lia, ?_⟩
  simp only [Nat.zero_add, Nat.not_lt_zero, ↓reduceIte]
  exact Nat.max_le.mpr ⟨Nat.le_trans (overallocation_mono (by lia)) reserve, by lia⟩

theorem capacity_increases (c : Nat) : c < nextCapacity c := Nat.le_max_left ..

theorem capacity_mono {a b : Nat} (le : a ≤ b) : capacityAfter a ≤ capacityAfter b := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => exact Nat.le_trans ih (Nat.le_of_lt (capacity_increases _))

theorem empty_push {allocation steps k old : Nat} (valid : old ≤ capacityAfter k)
    (arithmetic : 5*(old+1) ≤ wordMax)
    (length : old+1 ≤ capacityAfter steps) (last : capacityAfter steps ≤ allocation) :
    growEndFits allocation 0 (capacityAfter k) old 1 ∧
    ∃ j, (if old+1 ≤ capacityAfter k then capacityAfter k else max (overallocation (capacityAfter k)) (old+1)) =
      capacityAfter j := by
  by_cases room : old+1 ≤ capacityAfter k
  · exact ⟨⟨by lia, by lia, Or.inl (by lia)⟩, k, ite_eq_left room⟩
  have prior : k < steps := by
    apply Nat.lt_of_not_ge
    intro h
    exact room (Nat.le_trans length (capacity_mono h))
  have next := Nat.le_trans (capacity_mono (a := k+1) prior) last
  have full : old = capacityAfter k := by lia
  have growth : max (overallocation (capacityAfter k)) (old+1) = capacityAfter (k+1) := by
    simp only [full, capacityAfter, nextCapacity, Nat.max_comm]
  refine ⟨⟨by lia, by lia, Or.inr ⟨arithmetic, ?_⟩⟩, k+1, (ite_eq_right room).trans growth⟩
  simp only [Nat.zero_add, Nat.not_lt_zero, ↓reduceIte]
  rw [growth]
  exact next

end Vjl.ArrayGrowth
