/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Library
import Orbmod2.StorageBridge
import Orbmod2.MatrixBridge

open Vjl

namespace Orbmod2.Algorithm

private theorem indexed_permutation {g : List Int} {n : Int} (rows : g⟦1⟧ = n) (cols : g⟦2⟧ = n)
    (perm : Specs.permutes_vectors g ((2 : Int)^n.toNat)) {a b : Vertex n}
    (lt : b.val < a.val) : rowImage g n a.val ≠ rowImage g n b.val := by
  have top : (a.val : Int) < (2 : Int)^n.toNat := by exact_mod_cast a.isLt
  have neq := (perm (a.val : Int) (mem_irange.mpr ⟨by lia, by lia⟩)
    (b.val : Int) (mem_irange.mpr ⟨by lia, by lia⟩)).2.2
  rw [row_value rows cols, row_value rows cols] at neq
  exact fun eq => neq (by exact_mod_cast eq)

theorem domain_of_input {gens : List (List Int)} (input : Specs.orbit_input gens) :
    OrbitDomain gens (dimension gens) := by
  obtain ⟨nonempty, encodings, ⟨_, hi⟩, dimensions⟩ := input
  change Specs.orbit_dimension gens (dimension gens) at dimensions
  obtain ⟨count, packed, squares, ⟨lo, pairs⟩, stack⟩ := dimensions
  have square (g : Fin gens.length) :
      Specs.square_generator gens[g] (dimension gens) := by
    simpa only [one_based] using squares _ (index_in_range g)
  have shape (g : Fin gens.length) :
      gens[g]⟦1⟧ = dimension gens ∧ gens[g]⟦2⟧ = dimension gens ∧
      ((gens[g]).length : Int) = 2+dimension gens*dimension gens := by
    obtain ⟨⟨_, rows⟩, ⟨_, cols⟩, _⟩ := square g
    have encoded := encodings _ (index_in_range g)
    rw [one_based] at encoded
    exact ⟨rows, cols, by simpa only [rows, cols] using MatrixEncoding.size encoded⟩
  have matrices : MatrixInput gens (dimension gens) :=
    ⟨fun eq => nonempty (by simp [eq]), rfl, lo, hi, count, fun m hm => by
      obtain ⟨g, rfl⟩ := List.mem_iff_get.mp hm
      exact shape g, packed⟩
  refine ⟨matrices, ?_, result_fits_of_spec matrices pairs, todo_fits_of_spec matrices stack⟩
  intro g a b eq
  apply Fin.ext
  have same := congrArg Fin.val eq
  change rowImage gens[g] _ a.val = rowImage gens[g] _ b.val at same
  obtain ⟨rows, cols, _⟩ := shape g
  have perm := (square g).2.2.2
  rcases lt_trichotomy a.val b.val with lt | eq | gt
  · exact False.elim (indexed_permutation rows cols perm lt same.symm)
  · exact eq
  · exact False.elim (indexed_permutation rows cols perm gt same)

end Orbmod2.Algorithm
