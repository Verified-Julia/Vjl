/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.MatrixBridge
import Mathlib.Data.Finset.Max

open Vjl

namespace Orbmod2.Algorithm

open Specs renaming reaches_vector.value → specReach
open Specs.reaches_vector.value renaming ok → specReachDefined
open Specs renaming row_image → specRow
open Specs.row_image renaming ok → specRowDefined

theorem first_true {xs : List Int} {test : Int → Bool} (some : ∃ k ∈ xs, test k = true) :
    ∃ k ∈ xs, test k = true ∧ ∀ j ∈ xs, j < k → test j = false := by
  classical
  let hits := xs.toFinset.filter (fun k => test k = true)
  have nonempty : hits.Nonempty := by
    obtain ⟨k, hk, yes⟩ := some
    exact ⟨k, Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hk, yes⟩⟩
  obtain ⟨hk, yes⟩ := Finset.mem_filter.mp (Finset.min'_mem hits nonempty)
  refine ⟨_, List.mem_toFinset.mp hk, yes, ?_⟩
  intro j hj less
  exact Bool.eq_false_iff.mpr fun hit => (not_lt_of_ge
    (Finset.min'_le hits _ (Finset.mem_filter.mpr ⟨List.mem_toFinset.mpr hj, hit⟩))) less

theorem reach_within {gens : List (List Int)} {n : Int} (input : MatrixInput gens n)
    (depth : Nat) (x y : Vertex n) :
    specReachDefined gens x.val y.val depth = true ∧
      (specReach gens x.val y.val depth = true ↔ Traversal.within (generator gens n) x y depth) := by
  induction depth generalizing x y with
  | zero =>
    constructor
    · rw [specReachDefined, decide_eq_true_eq]
      simp
    · rw [specReach, decide_eq_true_eq]
      simp [Traversal.within, Fin.ext_iff]
  | succ depth ih =>
    have positive : (0 : Int) < (depth.succ : Int) := by lia
    have decrement : (depth.succ : Int) - 1 = (depth : Int) := by lia
    have step (g : Fin gens.length) :
        specRowDefined gens[g] x.val ∧ specRow gens[g] x.val = ((generator gens n g x).val : Int) := by
      obtain ⟨rows, cols, size⟩ := input.shape _ (List.getElem_mem g.isLt)
      exact ⟨row_defined input.dimension_lo rows cols size _, row_value rows cols _⟩
    have good (k : Int) (hk : k ∈ irange 1 gens.length) :
        specRowDefined gens⟦k⟧ x.val ∧ specReachDefined gens (specRow gens⟦k⟧ x.val) y.val depth = true := by
      obtain ⟨g, rfl⟩ := index_of_mem_range hk
      rw [one_based, (step g).2]
      exact ⟨(step g).1, (ih _ _).1⟩
    constructor
    · rw [specReachDefined, decide_eq_true_eq]
      intro _ _ k hk _
      simpa only [decrement] using good k hk
    · rw [specReach, decide_eq_true_eq]
      simp only [positive, true_implies, not_true_eq_false, false_implies, and_true, decrement]
      constructor
      · rintro (eq | ⟨k, hk, ⟨_, _, hit⟩, _⟩)
        · exact Or.inl (Fin.ext (by exact_mod_cast eq))
        · obtain ⟨g, rfl⟩ := index_of_mem_range hk
          rw [one_based, (step g).2] at hit
          exact Or.inr ⟨g, (ih _ _).2.mp hit⟩
      · rintro (rfl | ⟨g, path⟩)
        · exact Or.inl rfl
        · have possible : ∃ k ∈ irange 1 gens.length, specReach gens (specRow gens⟦k⟧ x.val) y.val depth = true := by
            exact ⟨_, index_in_range g, by rw [one_based, (step g).2]; exact (ih _ _).2.mpr path⟩
          obtain ⟨k, hk, hit, first⟩ := first_true possible
          exact Or.inr ⟨k, hk, ⟨(good k hk).1, (good k hk).2, hit⟩,
            fun j hj earlier => ⟨(good j hj).1, (good j hj).2, first j hj earlier⟩⟩

theorem reach_vertex {gens : List (List Int)} {n : Int} (input : MatrixInput gens n) (x y : Vertex n) :
    specReachDefined gens x.val y.val ((2 : Int)^n.toNat - 1) = true ∧
      (specReach gens x.val y.val ((2 : Int)^n.toNat - 1) = true ↔ Traversal.Reach (generator gens n) x y) := by
  have depth : ((Fintype.card (Vertex n) - 1 : Nat) : Int) = (2 : Int)^n.toNat - 1 := by
    rw [show Fintype.card (Vertex n) = 2^n.toNat by simp [Vertex],
      Int.natCast_sub (Nat.one_le_pow n.toNat 2 (by decide))]
    rfl
  rw [← depth]
  exact ⟨(reach_within input _ x y).1, (reach_within input _ x y).2.trans (Traversal.within_iff_reach _ _ _)⟩

theorem reach_bounded {gens : List (List Int)} {n x y : Int} (input : MatrixInput gens n)
    (xlo : 0 ≤ x) (xhi : x < (2 : Int)^n.toNat) (ylo : 0 ≤ y) (yhi : y < (2 : Int)^n.toNat) :
    specReachDefined gens x y ((2 : Int)^n.toNat-1) = true ∧
      (specReach gens x y ((2 : Int)^n.toNat-1) = true ↔
        Traversal.Reach (generator gens n) (vertex n x) (vertex n y)) := by
  have result := reach_vertex input (vertex n x) (vertex n y)
  rwa [vertex_value xlo xhi, vertex_value ylo yhi] at result

end Orbmod2.Algorithm
