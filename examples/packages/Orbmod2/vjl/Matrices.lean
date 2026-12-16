/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Packing
import Orbmod2.Storage
import Vjl.Proof.Lemmas

open Vjl

namespace Orbmod2.Algorithm

theorem one_based {α : Type*} [Inhabited α] (xs : List α) (j : Fin xs.length) :
    xs⟦(j.val : Int) + 1⟧ = xs[j] := by
  simp [idx, List.getD_eq_getElem?_getD, j.isLt]

theorem index_of_mem_range {α : Type*} {xs : List α} {k : Int} (hk : k ∈ irange 1 xs.length) :
    ∃ j : Fin xs.length, (j.val : Int) + 1 = k := by
  obtain ⟨lo, hi⟩ := mem_irange.mp hk
  exact ⟨⟨(k-1).toNat, by lia⟩, by simp only [Int.toNat_of_nonneg (by lia : 0 ≤ k-1)]; lia⟩

theorem index_in_range {α : Type*} {xs : List α} (j : Fin xs.length) :
    (j.val : Int) + 1 ∈ irange 1 xs.length := mem_irange.mpr ⟨by lia, by have := j.isLt; lia⟩

def dimension (gens : List (List Int)) : Int := gens⟦1⟧⟦1⟧

def entry (g : List Int) (n i j : Int) : Int := g⟦2 + i*n + (j+1)⟧

def columnPrefix (g : List Int) (n j : Int) (k : Nat) : Int :=
  Packing.pack k fun i => Packing.odd (entry g n i j)

structure MatrixInput (gens : List (List Int)) (n : Int) : Prop where
  nonempty : gens ≠ []
  dimension_eq : n = dimension gens
  dimension_lo : 0 ≤ n
  dimension_hi : n ≤ 63
  count_fits : max 1 n * gens.length < IntTy.i64.max
  shape : ∀ g ∈ gens, g⟦1⟧ = n ∧ g⟦2⟧ = n ∧ (g.length : Int) = 2+n*n
  packed_fits : n*gens.length ≤ (packedLimit : Int)

def PackedPrefix (gens : List (List Int)) (n : Int) (cols : List Int) (filled : Int) : Prop :=
  ∀ k j : Int, 1 ≤ k → k ≤ gens.length → 0 ≤ j → j < n →
    (k-1)*n+j+1 ≤ filled → cols⟦(k-1)*n+j+1⟧ = columnPrefix gens⟦k⟧ n j n.toNat

structure PackedColumns (gens : List (List Int)) (n : Int) (cols : List Int) : Prop where
  size : (cols.length : Int) = n*gens.length
  columns : PackedPrefix gens n cols cols.length

def dot (g : List Int) (n : Int) (x j : Nat) : Int :=
  ∑ i ∈ Finset.range n.toNat, ((x.testBit i).toNat : Int) * entry g n i j

def rowImage (g : List Int) (n : Int) (x : Nat) : Nat :=
  Packing.pack n.toNat fun j => Packing.odd (dot g n x j)

theorem rowImage_lt (g : List Int) (n : Int) (x : Nat) : rowImage g n x < 2^n.toNat :=
  Packing.pack_lt _ _

@[simp] theorem rowImage_zero (g : List Int) (n : Int) : rowImage g n 0 = 0 := by
  simp [rowImage, dot, Packing.pack, Packing.odd]

theorem column_matches (g : List Int) {n : Int} (width : n.toNat ≤ 64) (x j : Nat) :
    ((onesIn 64 ((columnPrefix g n j n.toNat).toNat &&& x) : Nat) : Int) % 2 = dot g n x j % 2 := by
  simpa only [columnPrefix, Int.toNat_natCast, dot] using
    Packing.column_parity width x (fun i => entry g n i j)

end Orbmod2.Algorithm
