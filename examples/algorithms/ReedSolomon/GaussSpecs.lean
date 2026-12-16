/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Field
import ReedSolomon.LinearSystem

open Vjl Vjl.Logic Matrix

noncomputable section

namespace ReedSolomon

def Cell (xs : List Int) (n i j : Int) : GF256 :=
  ofInt xs⟦(i-1)*(n+1)+j⟧

def reducedCell (xs : List Int) (n col pivot row j : Int) : GF256 :=
  let inv := (Cell xs n pivot col)⁻¹
  let source := if row = pivot then col else row
  if row = col then inv * Cell xs n pivot j
  else Cell xs n source j - (Cell xs n source col * inv) * Cell xs n pivot j

def MatrixShape (xs : List Int) (n : Int) : Prop :=
  1 ≤ n ∧ n ≤ 127 ∧ (xs.length : Int) = n * (n+1)

structure PivotScan (matrix : List Int) (n col width row : Int) : Prop where
  shape : MatrixShape matrix n
  column : 1 ≤ col ∧ col ≤ n
  stride : width = n+1
  index_lo : col ≤ row
  index_hi : row ≤ n+1
  skipped : ∀ r, col ≤ r → r < row → Cell matrix n r col = 0

structure PivotRow (matrix : List Int) (n col pivot : Int) : Prop where
  range : pivot = 0 ∨ col ≤ pivot ∧ pivot ≤ n
  zero : pivot = 0 → ∀ r, col ≤ r → r ≤ n → Cell matrix n r col = 0
  nonzero : pivot ≠ 0 → Cell matrix n pivot col ≠ 0

vjl_spec rs_pivot_row
  requires MatrixShape matrix n ∧ 1 ≤ col ∧ col ≤ n
  ensures PivotRow matrix n col result

vjl_loop rs_pivot_row.loop1
  invariant PivotScan matrix n col width row
  decreasing n+1-row

def PivotInput (matrix : List Int) (n col pivot : Int) : Prop :=
  MatrixShape matrix n ∧ 1 ≤ col ∧ col ≤ pivot ∧ pivot ≤ n ∧ Cell matrix n pivot col ≠ 0

def MatrixPrefix (out : List Int) (n row next : Int) (wanted : Int → Int → GF256) : Prop :=
  ∀ r j, 1 ≤ r → r ≤ n → 1 ≤ j → j ≤ n+1 → (r < row ∨ r = row ∧ j < next) →
    Cell out n r j = wanted r j

def BuiltCells (matrix out : List Int) (n col pivot row next : Int) : Prop :=
  MatrixPrefix out n row next (reducedCell matrix n col pivot)

structure EliminateRows (matrix out : List Int) (n col pivot width lead inverse row : Int) : Prop where
  input : PivotInput matrix n col pivot
  stride : width = n+1
  lead_eq : lead = (pivot-1) * width
  inverse_eq : ofInt inverse = (Cell matrix n pivot col)⁻¹
  size : out.length = matrix.length
  row_lo : 1 ≤ row
  row_hi : row ≤ n+1
  built : BuiltCells matrix out n col pivot row 1

structure EliminateEntries (matrix out : List Int)
    (n col pivot width lead inverse row base source scale j : Int) : Prop where
  input : PivotInput matrix n col pivot
  stride : width = n+1
  lead_eq : lead = (pivot-1) * width
  inverse_eq : ofInt inverse = (Cell matrix n pivot col)⁻¹
  size : out.length = matrix.length
  row_lo : 1 ≤ row
  row_hi : row ≤ n
  base_eq : base = (row-1) * width
  source_eq : source = if row = pivot then (col-1)*width else base
  scale_eq : ofInt scale = if row = col then ofInt inverse
    else Cell matrix n (if row = pivot then col else row) col * ofInt inverse
  index_lo : 1 ≤ j
  index_hi : j ≤ width+1
  built : BuiltCells matrix out n col pivot row j

structure Eliminated (matrix out : List Int) (n col pivot : Int) : Prop where
  size : out.length = matrix.length
  cells : BuiltCells matrix out n col pivot (n+1) 1

vjl_spec rs_eliminate returns fresh
  requires PivotInput matrix n col pivot
  ensures Eliminated matrix result n col pivot

vjl_loop rs_eliminate.loop1 fresh reduced
  invariant EliminateRows matrix reduced n col pivot width lead inverse row
  decreasing n+1-row, width+1

vjl_loop rs_eliminate.loop2 fresh reduced
  invariant EliminateEntries matrix reduced n col pivot width lead inverse row base source scale j
  decreasing n+1-row, width+1-j

structure Reduction (original current : List Int) (n col : Int) : Prop where
  shape : MatrixShape original n
  size : current.length = original.length
  column_lo : 1 ≤ col
  column_hi : col ≤ n+1
  equivalent : Gauss.RowEquivalent (augmented n.toNat original) (augmented n.toNat current)
  processed : Gauss.ReducedThrough (augmented n.toNat current) (col-1).toNat

vjl_spec rs_reduce_system returns fresh
  requires MatrixShape matrix n
  ensures ReducedSystem matrix n result

vjl_loop rs_reduce_system.loop1 fresh reduced
  invariant Reduction matrix reduced n col
  decreasing n+1-col

end ReedSolomon
