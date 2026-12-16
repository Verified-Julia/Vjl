/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import MappedSquares.Vector
import Mathlib.Tactic.Linarith

open Vjl
namespace MappedSquares

private theorem fits_square (x : Int) (lo : -100 ≤ x) (hi : x ≤ 100) : IntTy.i64.InRange (x * x) := by
  have square_le : x * x ≤ 100 ^ 2 := by
    nlinarith [mul_nonneg (by lia : 0 ≤ x + 100) (by lia : 0 ≤ 100 - x)]
  exact ⟨le_trans (by decide : IntTy.i64.min ≤ 0) (mul_self_nonneg x), le_trans square_le (by decide)⟩

private theorem unguarded : prog.Unguarded := by decide

private theorem squared_pair_correct : squared_pair.Claim := by
  intro args heap pre o
  obtain ⟨x, y, rfl, xFits, yFits, hx, hy⟩ := pre
  obtain ⟨loX, hiX⟩ := hx
  obtain ⟨loY, hiY⟩ := hy
  have xx := fits_square x loX hiX
  have yy := fits_square y loY hiY
  have execution : call prog quiet 20 squared_pair.id [squared_pair.self, .int .i64 x, .int .i64 y] heap =
      .ok (.tuple [.int .i64 (IntTy.i64.wrap (x * x)), .int .i64 (IntTy.i64.wrap (y * y))]) heap := by rfl'
  rw [IntTy.wrap_eq_self xx, IntTy.wrap_eq_self yy] at execution
  refine ⟨20, (call_unguarded unguarded (.of_nil rfl) execution o).imp (fun e => ?_) id⟩
  exact ⟨_, heap, e, x, y, (x * x, y * y), rfl, xFits, yFits, rfl,
    ⟨xx, yy⟩, Frame.refl _ _, rfl, rfl⟩

private theorem square_at_correct : square_at.Claim := by
  intro args heap pre o
  obtain ⟨i, rfl, width, lo, hi⟩ := pre
  have outputFits := fits_square i (by change 1 ≤ i at lo; lia) (by change i ≤ 3 at hi; lia)
  have preserved : Frame heap (heap ++ mapAllocations) [] :=
    ⟨by simp, fun _ before _ => List.getElem?_append_left before⟩
  refine ⟨350, (call_unguarded unguarded (.of_nil rfl) (vector_execution i lo hi heap) o).imp (fun e => ?_) id⟩
  exact ⟨_, _, e, i, i * i, rfl, width, rfl, outputFits, preserved, rfl⟩

theorem verified : Claims := by
  refine ⟨squared_pair_correct, square_at_correct, ?_, ?_⟩
  · exact ⟨[squared_pair.self, .int .i64 0, .int .i64 0], [], 0, 0, rfl,
      (by decide : IntTy.i64.InRange 0), (by decide : IntTy.i64.InRange 0),
      (by decide : ((-100 : Int) ≤ 0 ∧ (0 : Int) ≤ 100) ∧ ((-100 : Int) ≤ 0 ∧ (0 : Int) ≤ 100))⟩
  · exact ⟨[square_at.self, .int .i64 1], [], 1, rfl, (by decide : IntTy.i64.InRange 1),
      (by decide : (1 : Int) ≤ 1 ∧ (1 : Int) ≤ 3)⟩

end MappedSquares
