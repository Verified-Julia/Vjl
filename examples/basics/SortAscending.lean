/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.SortAscending
import Vjl.Proof.Logic.Verify

open Vjl

namespace SortAscending

private theorem sorted_neighbors (xs : List Int) (i : Int) (lo : 1 ≤ i) (hi : i < xs.length) :
    xs.mergeSort⟦i⟧ ≤ xs.mergeSort⟦i + 1⟧ := by
  have ordered := List.pairwise_mergeSort (le := fun (x y : Int) => decide (x ≤ y))
    (by intro a b c; simp; exact Int.le_trans) (by intro a b; simp; exact Int.le_total a b) xs
  have left : (i - 1).toNat < xs.mergeSort.length := by simpa using (show (i - 1).toNat < xs.length by lia)
  have right : (i + 1 - 1).toNat < xs.mergeSort.length := by simpa using (show (i + 1 - 1).toNat < xs.length by lia)
  have step := List.pairwise_iff_getElem.mp ordered _ _ left right (by lia)
  simp only [idx, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem left,
    List.getElem?_eq_getElem right, Option.getD_some]
  exact of_decide_eq_true step

private theorem occurrences_sorted (xs : List Int) (x : Int) :
    Specs.occurrences (xs.mergeSort fun a b => decide (a ≤ b)) x =
      Specs.occurrences xs x := by
  let weight (y : Int) := if y = x then (1 : Int) else 0
  unfold Specs.occurrences
  rw [map_eachindex _ weight, map_eachindex xs weight]
  simp only [List.sum_eq_foldr]
  exact ((List.mergeSort_perm xs _).map weight).foldr_eq' (f := (· + ·))
    (fun a _ b _ z => Int.add_left_comm b a z) 0

vjl_program

theorem verified : Claims := by
  vjl_verify [occurrences_sorted]
  case «sort_values!.entry.post(v).2» => simp [Logic.Obl]
  case «sort_values!.entry.post(v).3» =>
    simp only [Logic.Obl, List.length_mergeSort, mem_irange]
    intro i bounds
    exact sorted_neighbors v i bounds.1 (by lia)

end SortAscending
