/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Orbmod2.Algorithm
import Orbmod2.SearchState
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

open Vjl

namespace Orbmod2.Algorithm

open Specs renaming row_image → specRow
open Specs.row_image renaming ok → specRowDefined

private theorem sum_range_list (f : Nat → Int) (n : Nat) :
    ((List.range n).map f).sum = ∑ i ∈ Finset.range n, f i := by
  induction n with
  | zero => simp
  | succ n ih => simp [List.range_succ, Finset.sum_range_succ, ih]

theorem sum_coords (n : Int) (f : Int → Int) :
    ((irange 1 n).map f).sum = ∑ i ∈ Finset.range n.toNat, f ((i : Int)+1) := by
  simp only [irange, Int.sub_add_cancel, List.map_map]
  simpa [Function.comp_def, add_comm] using sum_range_list (fun k => f (1 + k)) n.toNat

private theorem coordinate_value (x i : Nat) :
    ((x.testBit i).toNat : Int) = Contract.Library.bit x i := by
  rw [Contract.Library.bit_eq]
  simp [Nat.toNat_testBit]

private theorem odd_value (z : Int) : ((Packing.odd z).toNat : Int) = z % 2 := by
  rcases z.emod_two_eq with h | h <;> simp [Packing.odd, h]

theorem row_value {g : List Int} {n : Int} (rows : g⟦1⟧ = n) (cols : g⟦2⟧ = n) (x : Nat) :
    specRow g x = (rowImage g n x : Int) := by
  rw [specRow, rows, cols]
  by_cases zero : n = 0
  · simp [zero, rowImage, Packing.pack]
  simp only [zero, or_self, if_false, rowImage, Packing.pack, Nat.cast_sum, Nat.cast_mul,
    Nat.cast_pow, Nat.cast_ofNat, odd_value]
  rw [sum_coords]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Int.add_sub_cancel, Int.toNat_natCast, Int.fmod_eq_emod_of_nonneg _ (by decide : (0 : Int) ≤ 2)]
  rw [sum_coords, mul_comm]
  congr 2
  unfold dot
  apply Finset.sum_congr rfl
  intro i _
  simp [coordinate_value, entry]

theorem row_defined {g : List Int} {n : Int} (nonneg : 0 ≤ n) (rows : g⟦1⟧ = n) (cols : g⟦2⟧ = n)
    (size : (g.length : Int) = 2+n*n) (x : Int) : specRowDefined g x := by
  have header : 2 ≤ (g.length : Int) := by rw [size]; have := Int.mul_nonneg nonneg nonneg; lia
  unfold specRowDefined
  refine ⟨⟨by decide, by lia⟩, ⟨by decide, header⟩, ?_⟩
  intro _ j hj
  rw [cols, mem_irange] at hj
  intro i hi
  rw [rows, mem_irange] at hi
  have base := Int.mul_nonneg (show 0 ≤ i-1 by lia) nonneg
  have tail := Int.mul_le_mul_of_nonneg_right (show i-1 ≤ n-1 by lia) nonneg
  rw [Int.sub_mul, Int.one_mul] at tail
  rw [cols, size]
  exact ⟨by lia, by lia⟩

end Orbmod2.Algorithm
