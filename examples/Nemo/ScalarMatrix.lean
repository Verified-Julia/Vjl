/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ScalarMatrix
import Vjl.Proof.Logic.Verify
import Nemo.ZZRingElemComparison
import Nemo.ZZMatrix
open Vjl Vjl.Logic
open ScalarMatrix.Specs renaming matrix_encoding → Encoded
open ScalarMatrix.Specs renaming diagonal_prefix → Diagonal
open ScalarMatrix.Specs renaming row_prefix → Row
open ScalarMatrix.Specs renaming rows_prefix → Rows
open ScalarMatrix.Specs.diagonal_prefix renaming d → DiagonalDefined
open ScalarMatrix.Specs.rows_prefix renaming d → RowsDefined
set_option maxHeartbeats 2000000
namespace ScalarMatrix

theorem encoding {x : List Int} (encoded : Encoded x) : Nemo.MatrixEncoding x := by
  unfold Encoded at encoded
  exact ⟨by lia, by lia, by lia, by lia, by lia, by lia⟩

theorem diagonal_defined {x : List Int} (encoded : Encoded x) (y : Int) :
    DiagonalDefined x y (min x⟦1⟧ x⟦2⟧) := by
  intro i member _
  obtain ⟨lower, upper⟩ := mem_irange.mp member
  have bound := Int.le_min.mp upper
  exact ⟨⟨by decide, (encoding encoded).header⟩,
    (encoding encoded).address lower bound.1 lower bound.2⟩

theorem rows_defined {x : List Int} (encoded : Encoded x) : RowsDefined x x⟦1⟧ := by
  intro i member _
  obtain ⟨row_lower, row_upper⟩ := mem_irange.mp member
  refine ⟨⟨by decide, (encoding encoded).header⟩, ?_⟩
  intro j column _ _
  obtain ⟨column_lower, column_upper⟩ := mem_irange.mp column
  exact ⟨⟨by decide, (encoding encoded).header⟩,
    (encoding encoded).address row_lower row_upper column_lower column_upper⟩

structure DiagonalLoop (x : List Int) (y : Int) (i_next i_iter : Int × Int × Unit) : Prop where
  encoded : Encoded x
  last : i_iter.2.1 = min x⟦1⟧ x⟦2⟧
  state : i_next.2.1 = i_next.1
  lower : 1 ≤ i_next.1
  upper : i_next.1 ≤ i_iter.2.1
  seen : Diagonal x y (i_next.1 - 1)

structure RowsLoop (x : List Int) (y : Int) (i_next i_iter : Int × Int × Unit) : Prop where
  encoded : Encoded x
  last : i_iter.2.1 = x⟦1⟧
  state : i_next.2.1 = i_next.1
  lower : 1 ≤ i_next.1
  upper : i_next.1 ≤ i_iter.2.1
  diagonal : Diagonal x y (min x⟦1⟧ x⟦2⟧)
  rows : Rows x (i_next.1 - 1)

structure ColumnsLoop (x : List Int) (y : Int) (j_next : Int × Int × Unit) (i : Int)
    (i_iter : Int × Int × Unit) (i_state : Int) (j_iter : Int × Int × Unit) : Prop where
  encoded : Encoded x
  row_last : i_iter.2.1 = x⟦1⟧
  row_state : i_state = i
  row_lower : 1 ≤ i
  row_upper : i ≤ x⟦1⟧
  last : j_iter.2.1 = x⟦2⟧
  state : j_next.2.1 = j_next.1
  lower : 1 ≤ j_next.1
  upper : j_next.1 ≤ j_iter.2.1
  diagonal : Diagonal x y (min x⟦1⟧ x⟦2⟧)
  rows : Rows x (i - 1)
  row : Row x i (j_next.1 - 1)

vjl_spec scalar_matrix
vjl_loop scalar_matrix.loop1
  invariant DiagonalLoop x y i_next i_iter
  decreasing i_iter.2.1 - i_next.1
vjl_loop scalar_matrix.loop2
  invariant RowsLoop x y i_next i_iter
  decreasing x⟦1⟧ - i_next.1, 1, 0
vjl_loop scalar_matrix.loop3
  invariant ColumnsLoop x y j_next i i_iter i_state j_iter
  decreasing x⟦1⟧ - i, 0, x⟦2⟧ - j_next.1
vjl_program
theorem verified : Claims := by
  vjl_verify grind [diagonal_defined, rows_defined]
  case «scalar_matrix.loop1.post(false).1» =>
    have header := (encoding encoded).header
    exact ⟨⟨⟨⟨by decide, by lia⟩, by decide, header⟩, diagonal_defined encoded y⟩,
      fun _ => ⟨⟨by decide, by lia⟩, rows_defined encoded⟩⟩
  case «scalar_matrix.Satisfiable» =>
    refine ⟨_, [], [0, 0], 0, rfl, ?_⟩
    vjl_witness
  case «lib_cmp__ZZRingElem__ZZRingElem.Realizable» | «lib_cmp__ZZRingElem__i64.Realizable» |
      «lib_cmp__ZZRingElem__u64.Realizable» => zz_cmp_realizable
  case «lib_AbstractAlgebra_number_of_rows__ZZMatrix.Realizable» =>
    rintro _ heap ⟨g, rfl, valid, encoded⟩
    have matrix := encoding encoded
    exact ⟨_, heap, g, g⟦1⟧, rfl, valid, rfl,
      ⟨Int.le_trans (by decide : IntTy.i64.min ≤ 0) matrix.rows_nonnegative, matrix.rows_fit⟩,
      Frame.refl .., ⟨⟨by decide, by have := matrix.header; lia⟩, rfl⟩⟩
  case «lib_AbstractAlgebra_number_of_columns__ZZMatrix.Realizable» =>
    rintro _ heap ⟨g, rfl, valid, encoded⟩
    have matrix := encoding encoded
    exact ⟨_, heap, g, g⟦2⟧, rfl, valid, rfl,
      ⟨Int.le_trans (by decide : IntTy.i64.min ≤ 0) matrix.columns_nonnegative, matrix.columns_fit⟩,
      Frame.refl .., ⟨⟨by decide, matrix.header⟩, rfl⟩⟩
  case «lib_getindex__ZZMatrix__i64__i64.Realizable» =>
    rintro _ heap ⟨g, i, j, rfl, valid, valid_i, valid_j, encoded, ⟨row_lower, _, row_upper⟩, column_lower, header, column_upper⟩
    have matrix := encoding encoded
    exact ⟨_, heap, g, i, j, _, rfl, valid, valid_i, valid_j, rfl, trivial, Frame.refl ..,
      ⟨header, matrix.address row_lower row_upper column_lower column_upper, rfl⟩⟩
end ScalarMatrix
