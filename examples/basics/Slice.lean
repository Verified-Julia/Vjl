/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Slice
import Vjl.Proof.Logic.Verify

open Vjl

namespace Slice

private theorem range_bounds (a b : Int) (n : Nat) :
    Prim.sliceInBounds a (max b (a - 1)) n ↔ b < a ∨ (1 ≤ a ∧ b ≤ n) := by
  simp only [Prim.sliceInBounds, Int.max_def]
  split <;> lia

private theorem slice_length (xs : List α) (a b : Int) (h : Prim.sliceInBounds a (max b (a - 1)) xs.length) :
    ((Vjl.slice xs a (max b (a - 1))).length : Int) =
      (if b < a then 0 else b - a + 1) := by
  by_cases empty : b < a
  · have stop : max b (a - 1) = a - 1 := Int.max_eq_right (by lia)
    simp [length_slice, stop, empty, show a - 1 - a + 1 = 0 by lia]
  · have stop : max b (a - 1) = b := Int.max_eq_left (by lia)
    rcases (range_bounds a b xs.length).mp h with invalid | ⟨lo, hi⟩
    · contradiction
    rw [stop, length_slice, ite_eq_right empty]
    have fits : (b - a + 1).toNat ≤ xs.length - (a - 1).toNat := by lia
    rw [Nat.min_eq_left fits, Int.toNat_of_nonneg (by lia)]

vjl_program

theorem verified : Claims := by
  vjl_verify for slice_length_or [range_bounds, slice_length]
  case «slice_rows.entry.post(rows,first,last).2» =>
    simp only [Logic.Obl, Int.max_eq_left (show first - 1 ≤ last by lia)]

end Slice
