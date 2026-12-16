/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Vandermonde
import ReedSolomon.CodeSpecs

open Polynomial Vjl Vjl.Logic

namespace ReedSolomon

structure ChienLoop (locator positions : List Int) (n i point : Int) : Prop where
  bound : 0 ≤ n ∧ n ≤ 255
  cursor : 1 ≤ i ∧ i ≤ n + 1
  roots : positions = rootPositions locator (i-1).toNat
  value : ofInt point = alpha ^ (i-1).toNat

structure MatrixInput (positions syndromes : List Int) : Prop where
  dimension : positions.length ≤ 127
  symbols : positions.length ≤ syndromes.length
  range : ∀ p ∈ positions, 1 ≤ p ∧ p ≤ 255

structure MagnitudeRow (p s matrix : List Int) (n width row : Int) : Prop where
  input : MatrixInput p s
  dim : n = p.length
  stride : width = n+1
  size : (matrix.length : Int) = n*width
  cursor : 0 ≤ row ∧ row ≤ n
  filled : MatrixPrefix matrix n (row+1) 1 (magnitudeEntry p s)

structure MagnitudeColumn (p s matrix : List Int) (n width row base col : Int) : Prop where
  input : MatrixInput p s
  dim : n = p.length
  stride : width = n+1
  size : (matrix.length : Int) = n*width
  row_bound : 0 ≤ row ∧ row < n
  base_eq : base = row*width
  cursor : 0 ≤ col ∧ col ≤ n
  filled : MatrixPrefix matrix n (row+1) (col+1) (magnitudeEntry p s)

def magnitudeSlot (positions : List Int) (j : Fin positions.length) : ℕ :=
  (positions.get j - 1).toNat

def magnitudeAt (positions solution : List Int) (j : Fin positions.length) : GF256 :=
  rightHandSide (augmented positions.length solution) j

structure AppliedMagnitudes (received positions solution out : List Int) (count : ℕ) : Prop where
  size : out.length = received.length
  corrected : ∀ j : Fin positions.length, j.val < count →
    out.getD (magnitudeSlot positions j) 0 =
      toInt (ofInt (received.getD (magnitudeSlot positions j) 0) + magnitudeAt positions solution j)
  untouched : ∀ k : ℕ, (∀ j : Fin positions.length, j.val < count → magnitudeSlot positions j ≠ k) →
    out.getD k 0 = received.getD k 0

structure MagnitudeInput (received pos solution : List Int) : Prop where
  word_bound : received.length ≤ 255
  positions : ValidPositions pos received.length
  dim : pos.length ≤ 127
  size : solution.length = pos.length * (pos.length+1)

structure MagnitudeLoop (received pos solution out : List Int) (n width j : Int) : Prop where
  input : MagnitudeInput received pos solution
  dim : n = pos.length
  stride : width = n+1
  cursor : 0 ≤ j ∧ j ≤ n
  written : AppliedMagnitudes received pos solution out j.toNat

vjl_spec rs_error_positions returns fresh
  requires 0 ≤ n ∧ n ≤ 255
  ensures result = rootPositions locator n.toNat

vjl_loop rs_error_positions.loop1 fresh positions
  invariant ChienLoop locator positions n i point
  decreasing n + 1 - i

vjl_spec rs_vandermonde_matrix returns fresh
  requires MatrixInput positions syndromes
  ensures MagnitudeMatrixResult positions syndromes result

vjl_loop rs_vandermonde_matrix.loop1 fresh matrix
  invariant MagnitudeRow positions syndromes matrix n width row
  decreasing n-row, 0

vjl_loop rs_vandermonde_matrix.loop2 fresh matrix
  invariant MagnitudeColumn positions syndromes matrix n width row base col
  decreasing n-row-1, n-col+1

vjl_spec rs_apply_magnitudes returns fresh
  requires MagnitudeInput received positions solution
  ensures AppliedMagnitudes received positions solution result positions.length

vjl_loop rs_apply_magnitudes.loop1 fresh out
  invariant MagnitudeLoop received positions solution out n width j
  decreasing n-j

vjl_spec rs_vandermonde_repair returns fresh
  requires received.length ≤ 255 ∧ syndromes.length ≤ 254 ∧ locator.length ≤ 256
  ensures RepairsErrors received syndromes locator result

end ReedSolomon
