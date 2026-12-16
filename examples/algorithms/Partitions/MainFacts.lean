/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.MainLoops
import Partitions.NextFacts

open Vjl Vjl.Logic

namespace Partitions

variable {p old_x x w old_lev lev old_cnt cnt C sums minsums v : List Int} {n capped depth t s : Int} {found : Bool}

theorem Listing.next_input
    (inv : Listing p old_x x w old_lev lev old_cnt cnt n C sums minsums capped v depth t s found) :
    NextInput w C sums minsums x lev cnt v capped depth t s := by
  have tables := inv.input.tables
  rw [← inv.x_len] at tables
  exact ⟨inv.input.same, tables, inv.stack⟩

theorem Listing.hit
    (inv : Listing p old_x x w old_lev lev old_cnt cnt n C sums minsums capped v depth t s found)
    (current : found = true) (same : x = p) : p ∈ Lst w C (C.length - 1) old_x.length n := by
  obtain ⟨seen, _, whole⟩ := inv.listed
  rw [← inv.x_len, whole, current, same]
  simp

theorem Listing.miss
    (inv : Listing p old_x x w old_lev lev old_cnt cnt n C sums minsums capped v depth t s found)
    (finished : ¬found = true) : ¬p ∈ Lst w C (C.length - 1) old_x.length n := by
  have none : found = false := by simpa using finished
  obtain ⟨seen, fresh, whole⟩ := inv.listed
  rw [none, inv.exhausted none, NextFacts.frames_zero] at whole
  simp only [Bool.false_eq_true, ite_false, List.append_nil, Tail] at whole
  rw [← inv.x_len, whole]
  exact fresh

theorem Listing.advance {x' lev' cnt' : List Int} {depth' t' s' : Int} {again : Bool}
    (inv : Listing p old_x x w old_lev lev old_cnt cnt n C sums minsums capped v depth t s found)
    (current : found = true) (differs : ¬x = p)
    (moved : Advanced w C x x' lev lev' cnt cnt' depth t s again depth' t' s') :
    Listing p old_x x' w old_lev lev' old_cnt cnt' n C sums minsums capped v depth' t' s'
      (decide (again = true)) := by
  have same_len := moved.x_len
  have total := inv.total
  have listed := moved.listed
  rw [total] at listed
  obtain ⟨seen, fresh, whole⟩ := inv.listed
  refine ⟨inv.input, same_len.trans inv.x_len, moved.stack, by have := moved.sum; lia, ⟨seen ++ [x], ?_, ?_⟩,
    fun yes => (moved.done (by simpa using yes)).1, fun no => moved.exhausted (by simpa using no)⟩
  · simp only [List.mem_append, List.mem_singleton, not_or]
    exact ⟨fresh, fun same => differs same.symm⟩
  · rw [same_len, whole, current, ← same_len, listed]
    simp only [ite_true, List.append_assoc, decide_eq_true_eq]

theorem Listing.lighter {x' lev' cnt' : List Int} {depth' t' s' : Int} {again : Bool}
    (current : found = true) (moved : Advanced w C x x' lev lev' cnt cnt' depth t s again depth' t' s') :
    Measure.Lt
      [if decide (again = true) = true then 1 else 0, ((weight (x'.length + 1) (frames lev' cnt' depth') : Nat) : Int).toNat]
      [if found = true then 1 else 0, ((weight (x.length + 1) (frames lev cnt depth) : Nat) : Int).toNat] := by
  rw [current]
  cases again with
  | false => exact Measure.lt_of_lt_after [] (by simp)
  | true =>
    have lighter := (moved.done rfl).2
    rw [moved.x_len] at lighter ⊢
    exact Measure.lt_of_lt_after [1] (by simpa using lighter)

theorem SearchInput.descend_input (input : SearchInput x w lev cnt n C sums minsums capped v)
    (n_hi : n ≤ IntTy.i64.max) :
    DescendInput w C sums minsums x lev cnt v capped 0 x.length n ((C.length : Int) - 1) := by
  have tables := input.tables
  have lev_len := input.lev_len
  have C_len := tables.C_len
  refine ⟨input.same, tables, ⟨Int.le_refl 0, Int.natCast_nonneg _, lev_len, input.cnt_len, ?_, Int.natCast_nonneg _,
    ?_, input.n_lo, ?_, ?_⟩, by lia, ?_, fun zero => input.settled (by lia)⟩
  · rw [NextFacts.frames_zero]
    trivial
  · rw [NextFacts.frames_zero]
    simp [used]
  · rw [NextFacts.frames_zero]
    simpa [usedSum] using n_hi
  · rw [NextFacts.frames_zero]
    simp [parts]
  · rw [NextFacts.frames_zero]
    exact Int.le_refl _

theorem SearchInput.listed {x' lev' cnt' : List Int} {depth' t' s' : Int} {found : Bool}
    (moved : Descended w C x x' lev lev' cnt cnt' 0 x.length n ((C.length : Int) - 1) found depth' t' s')
    (levels : 1 ≤ C.length) :
    s' + usedSum w (frames lev' cnt' depth') = n ∧
      Lst w C (C.length - 1) x.length n =
        (if found then [x'] else []) ++ Tail w C (frames lev' cnt' depth') x.length n [] := by
  have sum := moved.sum
  have listed := moved.listed
  have extends_old := moved.extends_old
  rw [NextFacts.frames_zero] at sum listed extends_old
  simp only [usedSum, Int.add_zero, parts, List.nil_append, List.map_id'] at sum listed
  rw [List.nil_append] at extends_old
  rw [← extends_old, show ((C.length : Int) - 1).toNat = C.length - 1 by lia] at listed
  exact ⟨sum, listed⟩

theorem SearchInput.start_found {x' lev' cnt' : List Int} {depth' t' s' : Int}
    (input : SearchInput x w lev cnt n C sums minsums capped v)
    (moved : Descended w C x x' lev lev' cnt cnt' 0 x.length n ((C.length : Int) - 1) true depth' t' s') :
    Listing p x x' w lev lev' cnt cnt' n C sums minsums capped v depth' t' s' true := by
  obtain ⟨sum, listed⟩ := SearchInput.listed moved input.tables.C_len
  refine ⟨input, moved.x_len, moved.stack, sum, ⟨[], List.not_mem_nil, ?_⟩, moved.done, fun no => by simp at no⟩
  rw [moved.x_len, listed]
  simp

theorem SearchInput.retry_input {x' lev' cnt' : List Int} {depth' t' s' : Int} {found : Bool}
    (input : SearchInput x w lev cnt n C sums minsums capped v)
    (moved : Descended w C x x' lev lev' cnt cnt' 0 x.length n ((C.length : Int) - 1) found depth' t' s') :
    NextInput w C sums minsums x' lev' cnt' v capped depth' t' s' := by
  have tables := input.tables
  rw [← moved.x_len] at tables
  exact ⟨input.same, tables, moved.stack⟩

theorem SearchInput.start_retry {x' lev' cnt' x'' lev'' cnt'' : List Int} {depth' t' s' depth'' t'' s'' : Int}
    {again : Bool} (input : SearchInput x w lev cnt n C sums minsums capped v)
    (moved : Descended w C x x' lev lev' cnt cnt' 0 x.length n ((C.length : Int) - 1) false depth' t' s')
    (retried : Advanced w C x' x'' lev' lev'' cnt' cnt'' depth' t' s' again depth'' t'' s'') :
    Listing p x x'' w lev lev'' cnt cnt'' n C sums minsums capped v depth'' t'' s'' (decide (again = true)) := by
  obtain ⟨sum, listed⟩ := SearchInput.listed moved input.tables.C_len
  have later := retried.listed
  rw [sum, retried.x_len, moved.x_len] at later
  refine ⟨input, retried.x_len.trans moved.x_len, retried.stack, by have := retried.sum; lia,
    ⟨[], List.not_mem_nil, ?_⟩, fun yes => (retried.done (by simpa using yes)).1,
    fun no => retried.exhausted (by simpa using no)⟩
  rw [retried.x_len, moved.x_len, listed, later]
  simp

end Partitions
