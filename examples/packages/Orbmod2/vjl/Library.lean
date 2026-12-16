/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Orbmod2.Algorithm
import Vjl.Proof.Logic.Verify

open Vjl
open Orbmod2.Algorithm.Specs renaming matrix_encoding → Encoded

namespace Orbmod2.Algorithm

namespace MatrixEncoding

variable {g : List Int}

theorem hasDimensions (h : Encoded g) : 2 ≤ (g.length : Int) := h.1

theorem rows (h : Encoded g) : 0 ≤ g⟦1⟧ ∧ g⟦1⟧ ≤ IntTy.i64.max := by
  unfold Encoded at h
  lia

theorem cols (h : Encoded g) : 0 ≤ g⟦2⟧ ∧ g⟦2⟧ ≤ IntTy.i64.max := by
  unfold Encoded at h
  lia

theorem size (h : Encoded g) : (g.length : Int) = 2 + g⟦1⟧ * g⟦2⟧ := by
  unfold Encoded at h
  lia

theorem address (encoded : Encoded g) {i j : Int}
    (row : 1 ≤ i ∧ i ≤ g⟦1⟧) (col : 1 ≤ j ∧ j ≤ g⟦2⟧) :
    1 ≤ 2 + (i-1)*g⟦2⟧ + j ∧ 2 + (i-1)*g⟦2⟧ + j ≤ g.length := by
  have lo := Int.mul_nonneg (by lia : 0 ≤ i-1) (cols encoded).1
  have hi := Int.mul_le_mul_of_nonneg_right (by lia : i-1 ≤ g⟦1⟧-1) (cols encoded).1
  rw [Int.sub_mul, Int.one_mul] at hi
  rw [size encoded]
  lia

end MatrixEncoding

theorem row_image_defined {g : List Int} (encoded : Encoded g) (x : Int) :
    Specs.row_image.ok g x := by
  have len := MatrixEncoding.hasDimensions encoded
  exact ⟨by lia, by lia, fun _ j hj i hi => MatrixEncoding.address encoded (mem_irange.mp hi) (mem_irange.mp hj)⟩

theorem lib_AbstractAlgebra_number_of_rows__ZZMatrix.Realizable.proof :
    lib_AbstractAlgebra_number_of_rows__ZZMatrix.Realizable := by
  rintro _ heap ⟨g, rfl, valid, encoded⟩
  have rows := MatrixEncoding.rows encoded
  have len := MatrixEncoding.hasDimensions encoded
  exact ⟨_, heap, g, g⟦1⟧, rfl, valid, rfl,
    ⟨Int.le_trans (by decide : IntTy.i64.min ≤ 0) rows.1, rows.2⟩,
    Frame.refl .., ⟨by lia, rfl⟩⟩

theorem lib_AbstractAlgebra_number_of_columns__ZZMatrix.Realizable.proof :
    lib_AbstractAlgebra_number_of_columns__ZZMatrix.Realizable := by
  rintro _ heap ⟨g, rfl, valid, encoded⟩
  have cols := MatrixEncoding.cols encoded
  have len := MatrixEncoding.hasDimensions encoded
  exact ⟨_, heap, g, g⟦2⟧, rfl, valid, rfl,
    ⟨Int.le_trans (by decide : IntTy.i64.min ≤ 0) cols.1, cols.2⟩,
    Frame.refl .., ⟨by lia, rfl⟩⟩

theorem lib_getindex__ZZMatrix__i64__i64.Realizable.proof : lib_getindex__ZZMatrix__i64__i64.Realizable := by
  rintro _ heap ⟨g, i, j, rfl, valid, hi, hj, encoded, ⟨ilo, _, ihi⟩, jlo, header, jhi⟩
  have addr := MatrixEncoding.address encoded ⟨ilo, ihi⟩ ⟨jlo, jhi⟩
  exact ⟨_, heap, g, i, j, _, rfl, valid, hi, hj, rfl, trivial,
    Frame.refl .., ⟨header, addr, rfl⟩⟩

theorem lib_isodd__ZZRingElem.Realizable.proof : lib_isodd__ZZRingElem.Realizable := by
  rintro _ heap ⟨x, rfl, valid, _⟩
  exact ⟨_, heap, x, decide (x % 2 = 1), rfl, valid, rfl, trivial, Frame.refl .., rfl⟩

end Orbmod2.Algorithm
