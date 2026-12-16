/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Partition

open Vjl

namespace Orbmod2.Algorithm

open Specs renaming orbit_minimum → specMinimum
open Specs renaming result_storage_fits → resultFits
open Specs renaming todo_storage_fits → todoFits
open Specs renaming orbit_cardinality → specCard

private theorem minimum_iff {gens : List (List Int)} {n : Int} (input : MatrixInput gens n) (r : Vertex n) :
    specMinimum gens r.val ((2 : Int)^n.toNat) ↔ r ∈ Traversal.minima (generator gens n) := by
  rw [Traversal.mem_minima]
  constructor
  · intro least v hv
    apply le_of_not_gt
    intro lower
    have bound : (v.val : Int) < (r.val : Int) := by exact_mod_cast lower
    have misses := (least (v.val : Int) (mem_irange.mpr ⟨by lia, by lia⟩)).2
    have hits := (reach_vertex input r v).2.mpr (Traversal.mem_orbit.mp hv)
    exact Bool.noConfusion (misses.symm.trans hits)
  · intro least z hz
    obtain ⟨lo, last⟩ := mem_irange.mp hz
    have bound : (r.val : Int) < (2 : Int)^n.toNat := by exact_mod_cast r.isLt
    have hi : z < (2 : Int)^n.toNat := by lia
    have result := reach_vertex input r (vertex n z)
    rw [vertex_value lo hi] at result
    refine ⟨result.1, Bool.eq_false_iff.mpr (fun hit => ?_)⟩
    have order := least _ (Traversal.mem_orbit.mpr (result.2.mp hit))
    have orderInt : (r.val : Int) ≤ (vertex n z).val := Int.ofNat_le.mpr order
    rw [vertex_value lo hi] at orderInt
    lia

private theorem minimum_count {gens : List (List Int)} {n : Int} (input : MatrixInput gens n) :
    ((irange 0 ((2 : Int)^n.toNat-1)).map (fun r => if specMinimum gens r ((2 : Int)^n.toNat) then (1 : Int) else 0)).sum =
      ((Traversal.minima (generator gens n)).card : Int) := by
  classical
  let indicator (r : Int) := if specMinimum gens r ((2 : Int)^n.toNat) then (1 : Int) else 0
  change ((irange 0 ((2 : Int)^n.toNat-1)).map indicator).sum = _
  calc
    _ = ∑ r : Vertex n, indicator r.val := vertex_sum (2^n.toNat) indicator
    _ = ∑ r : Vertex n, if r ∈ Traversal.minima (generator gens n) then 1 else 0 := by
      apply Finset.sum_congr rfl
      intro r _
      simp only [indicator, minimum_iff input r]
    _ = _ := by rw [← Finset.sum_filter]; simp [Traversal.minima]

theorem result_storage_iff {gens : List (List Int)} {n : Int} (input : MatrixInput gens n) :
    resultFits gens ((2 : Int)^n.toNat) resultLimit ↔ (Traversal.minima (generator gens n)).card ≤ resultLimit := by
  constructor
  · rintro (small | ⟨_, fits⟩)
    · have all : (Traversal.minima (generator gens n)).card ≤ 2^n.toNat := by
        simpa only [Fintype.card_fin] using (Traversal.minima (generator gens n)).card_le_univ
      exact all.trans (by exact_mod_cast small)
    · rw [minimum_count input] at fits
      exact_mod_cast fits
  · intro fits
    refine Or.inr ⟨?_, by rw [minimum_count input]; exact_mod_cast fits⟩
    intro rep hrep x hx _
    obtain ⟨rlo, rhi⟩ := mem_irange.mp hrep
    obtain ⟨xlo, xhi⟩ := mem_irange.mp hx
    exact (reach_bounded input rlo (by lia) xlo (by lia)).1

theorem todo_storage_iff {gens : List (List Int)} {n : Int} (input : MatrixInput gens n) :
    todoFits gens ((2 : Int)^n.toNat) todoLimit ↔
      gens.length = 1 ∨ ∀ v, (Traversal.orbit (generator gens n) v).card ≤ todoLimit := by
  constructor
  · rintro (small | ⟨single, _⟩ | fits)
    · refine Or.inr fun v => ?_
      have all : (Traversal.orbit (generator gens n) v).card ≤ 2^n.toNat := by
        simpa only [Fintype.card_fin] using (Traversal.orbit (generator gens n) v).card_le_univ
      exact all.trans (by exact_mod_cast small)
    · exact Or.inl (by exact_mod_cast single)
    · refine Or.inr fun v => ?_
      have range : (v.val : Int) < (2 : Int)^n.toNat := by exact_mod_cast v.isLt
      have bound := (fits (v.val : Int) (mem_irange.mpr ⟨by lia, by lia⟩)).2
      have cardinal := orbit_count input (rep := (v.val : Int)) (by lia) range
      rw [vertex_of_fin] at cardinal
      change specCard gens v.val ((2 : Int)^n.toNat) ≤ (todoLimit : Int) at bound
      rw [show specCard gens v.val ((2 : Int)^n.toNat) = _ from cardinal] at bound
      exact_mod_cast bound
  · rintro (single | fits)
    · exact Or.inr (Or.inl ⟨by exact_mod_cast single, by decide⟩)
    · refine Or.inr (Or.inr (fun r hr => ?_))
      obtain ⟨lo, last⟩ := mem_irange.mp hr
      have hi : r < (2 : Int)^n.toNat := by lia
      have cardinal := orbit_count input lo hi
      refine ⟨?_, le_trans cardinal.le (by exact_mod_cast fits (vertex n r))⟩
      intro x hx
      obtain ⟨xlo, xlast⟩ := mem_irange.mp hx
      exact (reach_bounded input lo hi xlo (by lia)).1

theorem result_fits_of_spec {gens : List (List Int)} {n : Int} (input : MatrixInput gens n)
    (h : resultFits gens ((2 : Int)^n.toNat) resultLimit) : (Traversal.minima (generator gens n)).card ≤ resultLimit :=
  (result_storage_iff input).mp h

theorem todo_fits_of_spec {gens : List (List Int)} {n : Int} (input : MatrixInput gens n)
    (h : todoFits gens ((2 : Int)^n.toNat) todoLimit) :
    gens.length = 1 ∨ ∀ v, (Traversal.orbit (generator gens n) v).card ≤ todoLimit :=
  (todo_storage_iff input).mp h

theorem single_cycle_fits {gens : List (List Int)} {n : Int} (input : MatrixInput gens n)
    (single : gens.length = 1) (cycle : ∀ u v : Vertex n, 0 < u.val → 0 < v.val → Traversal.Reach (generator gens n) u v) :
    resultFits gens ((2 : Int)^n.toNat) resultLimit ∧ todoFits gens ((2 : Int)^n.toNat) todoLimit := by
  have reps : Traversal.minima (generator gens n) ⊆ {vertex n 0, vertex n 1} := by
    intro r hr
    by_cases zero : r.val = 0
    · exact Finset.mem_insert.mpr (Or.inl (Fin.ext (by simpa [vertex] using zero)))
    · have positive := Nat.pos_of_ne_zero zero
      have space : 1 < 2 ^ n.toNat := by have := r.isLt; lia
      have one : (vertex n 1).val = 1 := by simp [vertex, Nat.mod_eq_of_lt space]
      have path := cycle r (vertex n 1) positive (by rw [one]; decide)
      have small := (Traversal.mem_minima.mp hr) _ (Traversal.mem_orbit.mpr path)
      change r.val ≤ (vertex n 1).val at small
      exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr (Fin.ext (by lia))))
  have two : ({vertex n 0, vertex n 1} : Finset _).card ≤ 2 :=
    (Finset.card_insert_le ..).trans (by simp)
  exact ⟨(result_storage_iff input).mpr ((Finset.card_le_card reps).trans (two.trans (by decide))),
    (todo_storage_iff input).mpr (Or.inl single)⟩

end Orbmod2.Algorithm
