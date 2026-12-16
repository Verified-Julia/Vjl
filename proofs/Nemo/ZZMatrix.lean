/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace Nemo

structure MatrixEncoding (g : List Int) : Prop where
  header : 2 ≤ (g.length : Int)
  rows_nonnegative : 0 ≤ g⟦1⟧
  rows_fit : g⟦1⟧ ≤ IntTy.i64.max
  columns_nonnegative : 0 ≤ g⟦2⟧
  columns_fit : g⟦2⟧ ≤ IntTy.i64.max
  size : (g.length : Int) = 2 + g⟦1⟧ * g⟦2⟧

namespace MatrixEncoding

variable {g : List Int}

theorem address (encoded : MatrixEncoding g) {i j : Int}
    (row_lower : 1 ≤ i) (row_upper : i ≤ g⟦1⟧) (column_lower : 1 ≤ j) (column_upper : j ≤ g⟦2⟧) :
    1 ≤ 2 + (i - 1) * g⟦2⟧ + j ∧ 2 + (i - 1) * g⟦2⟧ + j ≤ g.length := by
  have lower := Int.mul_nonneg (by lia : 0 ≤ i - 1) encoded.columns_nonnegative
  have upper := Int.mul_le_mul_of_nonneg_right (by lia : i - 1 ≤ g⟦1⟧ - 1) encoded.columns_nonnegative
  rw [Int.sub_mul, Int.one_mul] at upper
  rw [encoded.size]
  lia

end MatrixEncoding

end Nemo
