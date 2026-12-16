/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.ActionSpec
import Orbmod2.MatrixBridge

open Vjl

namespace Orbmod2.Algorithm

theorem column_index {gens n cols} (domain : MatrixInput gens n) (packed : PackedColumns gens n cols)
    (g : Fin gens.length) :
    0 ≤ (g.val : Int)*n ∧ (g.val : Int)*n+n ≤ cols.length ∧ (cols.length : Int) < IntTy.i64.max := by
  have gn : (g.val : Int) + 1 ≤ gens.length := by have := g.isLt; lia
  have endCol := Int.mul_le_mul_of_nonneg_right gn domain.dimension_lo
  have maxDim := Int.mul_le_mul_of_nonneg_right (Int.le_max_right 1 n) (Int.natCast_nonneg gens.length)
  rw [Int.add_mul, Int.one_mul] at endCol
  rw [packed.size, Int.mul_comm n]
  exact ⟨Int.mul_nonneg (by lia) domain.dimension_lo, endCol, by
    rw [Int.mul_comm]
    exact lt_of_le_of_lt maxDim domain.count_fits⟩

theorem product_image {gens n cols} (domain : MatrixInput gens n) (packed : PackedColumns gens n cols)
    (g : Fin gens.length) (x : Vertex n) :
    productPrefix cols ((g.val : Int)*n+1) x.val n = ((generator gens n g x).val : Int) := by
  unfold productPrefix generator rowImage
  apply congrArg Nat.cast
  unfold Packing.pack
  apply Finset.sum_congr rfl
  intro j hj
  have jn : (j : Int) < n := by have := Finset.mem_range.mp hj; have := domain.dimension_lo; lia
  obtain ⟨_, endCol, _⟩ := column_index domain packed g
  have genBounds := mem_irange.mp (index_in_range g)
  have col := packed.columns ((g.val : Int)+1) j genBounds.1 genBounds.2 (by lia) jn (by simp; lia)
  rw [one_based] at col
  simp only [Int.add_sub_cancel] at col
  simp only [Int.toNat_natCast]
  rw [show (g.val : Int)*n+1+j = (g.val : Int)*n+j+1 by lia, col]
  have parity := column_matches gens[g] (n := n) (by have := domain.dimension_hi; lia) x.val j
  simp only [Packing.odd]
  have eqBit : (onesIn 64 ((columnPrefix gens[g] n j n.toNat).toNat &&& x.val) % 2 = 1) ↔ dot gens[g] n x.val j % 2 = 1 := by
    rw [← parity]
    change _ ↔ (↑(onesIn 64 ((columnPrefix gens[g] n j n.toNat).toNat &&& x.val) % 2) : Int) = ↑(1 : Nat)
    exact Int.ofNat_inj.symm
  simp only [eqBit]

end Orbmod2.Algorithm
