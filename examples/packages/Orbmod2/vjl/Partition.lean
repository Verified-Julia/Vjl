/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Reachability
import Mathlib.Data.Fintype.BigOperators

open Vjl

namespace Orbmod2.Algorithm

open Specs renaming reaches_vector.value → specReach
open Specs.reaches_vector.value renaming ok → specReachDefined
open Specs renaming describes_orbit → describes
open Specs renaming increasing_representatives → increasing
open Specs renaming covers_vectors → covers

abbrev plainPairs (out : Pairs) : List (Int × Int) := out.map fun p => (p.1, p.2.1)

private theorem pair_at (out : Pairs) (j : Fin out.length) :
    (plainPairs out)⟦(j.val : Int)+1⟧ = (out[j.val].1, out[j.val].2.1) := by
  simp [idx, plainPairs, List.getD_eq_getElem?_getD, j.isLt]

theorem vertex_sum (size : Nat) (f : Int → Int) :
    ((irange 0 ((size : Int)-1)).map f).sum = ∑ v : Fin size, f v.val := by
  simp only [irange, Int.sub_zero, Int.sub_add_cancel, Int.toNat_natCast, Int.zero_add, List.map_map,
    Fin.sum_univ_eq_sum_range (fun j : Nat => f j)]
  simpa only [List.toFinset_range, Function.comp_def] using
    (List.sum_toFinset (fun j : Nat => f j) (List.nodup_range (n := size))).symm

theorem orbit_count {gens : List (List Int)} {n rep : Int} (input : MatrixInput gens n)
    (lo : 0 ≤ rep) (hi : rep < (2 : Int)^n.toNat) :
    ((irange 0 ((2 : Int)^n.toNat - 1)).map (fun x =>
      if specReachDefined gens rep x ((2 : Int)^n.toNat-1) = true ∧
        specReach gens rep x ((2 : Int)^n.toNat-1) = true then (1 : Int) else 0)).sum =
      ((Traversal.orbit (generator gens n) (vertex n rep)).card : Int) := by
  classical
  let orbit := Traversal.orbit (generator gens n) (vertex n rep)
  let indicator (x : Int) := if specReachDefined gens rep x ((2 : Int)^n.toNat-1) = true ∧
      specReach gens rep x ((2 : Int)^n.toNat-1) = true then (1 : Int) else 0
  change ((irange 0 ((2 : Int)^n.toNat-1)).map indicator).sum = _
  calc
    _ = ∑ v : Vertex n, indicator v.val := vertex_sum (2^n.toNat) indicator
    _ = ∑ v : Vertex n, if v ∈ orbit then (1 : Int) else 0 := by
      apply Finset.sum_congr rfl
      intro v _
      have result := reach_vertex input (vertex n rep) v
      rw [vertex_value lo hi] at result
      simp only [indicator, result.1, true_and, result.2, orbit, Traversal.mem_orbit]
    _ = _ := by
      rw [← Finset.sum_filter]
      simp [orbit, Traversal.orbit]

private theorem describes_entry {gens : List (List Int)} {n rep size : Int} (input : MatrixInput gens n)
    (repLo : 0 ≤ rep) (repHi : rep < (2 : Int)^n.toNat)
    (count : size = ((Traversal.orbit (generator gens n) (vertex n rep)).card : Int))
    (least : ∀ v ∈ Traversal.orbit (generator gens n) (vertex n rep), vertex n rep ≤ v) :
    describes gens (size, rep) ((2 : Int)^n.toNat) := by
  refine ⟨repHi, ?_, ?_, count.trans (orbit_count input repLo repHi).symm⟩
  · intro x hx
    obtain ⟨lo, last⟩ := mem_irange.mp hx
    have hi : x < (2 : Int)^n.toNat := by lia
    obtain ⟨valid, law⟩ := reach_bounded input repLo repHi lo hi
    refine ⟨valid, Bool.eq_false_iff.mpr (fun hit => ?_)⟩
    have ordered := least _ (Traversal.mem_orbit.mpr (law.mp hit))
    have order : ((vertex n rep).val : Int) ≤ (vertex n x).val := Int.ofNat_le.mpr ordered
    rw [vertex_value repLo repHi, vertex_value lo hi] at order
    lia
  · intro x hx
    obtain ⟨lo, last⟩ := mem_irange.mp hx
    exact (reach_bounded input repLo repHi lo (by lia : x < (2 : Int)^n.toNat)).1

private theorem ordered_output {out : Pairs} {n : Int}
    (order : (representatives n out).Pairwise (fun p q => p.2 < q.2))
    (encoded : ∀ p ∈ out, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < (2 : Int)^n.toNat) :
    increasing (plainPairs out) := by
  have sorted := List.pairwise_map.mp order
  intro k hk
  obtain ⟨lo, hi⟩ := mem_irange.mp hk
  have length_eq : (plainPairs out).length = out.length := by simp [plainPairs]
  rw [length_eq] at hi
  obtain ⟨i, first⟩ := index_of_mem_range (xs := out) (k := k-1) (mem_irange.mpr ⟨by lia, by lia⟩)
  obtain ⟨j, second⟩ := index_of_mem_range (xs := out) (k := k) (mem_irange.mpr ⟨by lia, hi⟩)
  have adjacent {a b : Nat} {s : Int} (prev : (a : Int)+1 = s-1) (next : (b : Int)+1 = s) : a < b := by lia
  have less := List.pairwise_iff_getElem.mp sorted i.val j.val i.isLt j.isLt (adjacent first second)
  have integers : ((vertex n out[i.val].2.1).val : Int) < (vertex n out[j.val].2.1).val := Int.ofNat_lt.mpr less
  obtain ⟨_, ilo, ihi⟩ := encoded _ (List.getElem_mem i.isLt)
  obtain ⟨_, jlo, jhi⟩ := encoded _ (List.getElem_mem j.isLt)
  rw [vertex_value ilo ihi, vertex_value jlo jhi] at integers
  rw [← first, ← second, pair_at, pair_at]
  exact integers

private theorem covered_output {gens : List (List Int)} {n : Int} {out : Pairs} (input : MatrixInput gens n)
    (settled : Traversal.Settled (generator gens n) (representatives n out) Finset.univ)
    (encoded : ∀ p ∈ out, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < (2 : Int)^n.toNat) :
    covers gens (plainPairs out) ((2 : Int)^n.toNat) := by
  intro x hx
  obtain ⟨lo, last⟩ := mem_irange.mp hx
  have hi : x < (2 : Int)^n.toNat := by lia
  let test (k : Int) := specReach gens ((plainPairs out)⟦k⟧.2) x ((2 : Int)^n.toNat-1)
  let indices := irange 1 ((plainPairs out).length : Int)
  have law (j : Fin out.length) :
      specReachDefined gens ((plainPairs out)⟦(j.val : Int)+1⟧.2) x ((2 : Int)^n.toNat-1) = true ∧
        (test ((j.val : Int)+1) = true ↔ Traversal.Reach (generator gens n) (vertex n out[j.val].2.1) (vertex n x)) := by
    obtain ⟨_, rlo, rhi⟩ := encoded _ (List.getElem_mem j.isLt)
    simpa only [test, pair_at] using reach_bounded input rlo rhi lo hi
  have available : ∃ k ∈ indices, test k = true := by
    obtain ⟨p, hp, path⟩ := (settled.covered (vertex n x)).mp (Finset.mem_univ _)
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
    obtain ⟨j, hj, atIdx⟩ := List.getElem_of_mem hq
    let g : Fin out.length := ⟨j, hj⟩
    exact ⟨_, by simpa [indices, plainPairs] using index_in_range g, (law g).2.mpr (atIdx ▸ path)⟩
  have valid (k : Int) (hk : k ∈ indices) :
      specReachDefined gens ((plainPairs out)⟦k⟧.2) x ((2 : Int)^n.toNat-1) = true := by
    obtain ⟨j, rfl⟩ := index_of_mem_range (xs := out) (by simpa [indices, plainPairs] using hk)
    exact (law j).1
  obtain ⟨k, hk, hit, first⟩ := first_true available
  exact ⟨k, hk, ⟨valid k hk, hit⟩, fun j hj earlier => ⟨valid j hj, first j hj earlier⟩⟩

theorem partition_of_settled {gens : List (List Int)} {n : Int} {out : Pairs}
    (domain : OrbitDomain gens n)
    (settled : Traversal.Settled (generator gens n) (representatives n out) Finset.univ)
    (encoded : ∀ p ∈ out, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < (2 : Int)^n.toNat) :
    orbmod2.ensures () gens (plainPairs out) := by
  have hasGen : 1 ≤ (gens.length : Int) := by
    have pos := List.length_pos_iff.mpr domain.nonempty
    lia
  have size := (domain.shape gens⟦1⟧ (idx_mem (by decide) hasGen)).2.2
  have head : 1 ≤ (gens⟦1⟧.length : Int) := by
    rw [size]
    have := Int.mul_nonneg domain.dimension_lo domain.dimension_lo
    lia
  have dim : gens⟦1⟧⟦1⟧ = n := domain.dimension_eq.symm
  change Specs.orbit_partition gens (plainPairs out)
  unfold Specs.orbit_partition
  rw [dim]
  refine ⟨⟨by decide, hasGen⟩, ⟨by decide, head⟩, domain.dimension_lo, ?_,
    ordered_output settled.ordered encoded, covered_output domain.toMatrixInput settled encoded⟩
  intro k hk
  obtain ⟨g, rfl⟩ := index_of_mem_range (xs := out) (by simpa [plainPairs] using hk)
  rw [pair_at]
  have hm := List.getElem_mem g.isLt
  obtain ⟨lo, repLo, repHi⟩ := encoded _ hm
  obtain ⟨count, least⟩ := settled.correct _ (List.mem_map.mpr ⟨_, hm, rfl⟩)
  apply describes_entry domain.toMatrixInput repLo repHi _ least
  change out[g.val].1.toNat = _ at count
  rw [← count, Int.toNat_of_nonneg lo]

end Orbmod2.Algorithm
