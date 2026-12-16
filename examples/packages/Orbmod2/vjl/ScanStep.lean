/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Visit
import Orbmod2.Product

open Vjl

namespace Orbmod2.Algorithm

variable {gens : List (List Int)} {cols seen todo : List Int} {out : Pairs}
  {n ngens shift mask total rep len count x i cursor first last : Int}

def Scanning.index (s : Scanning gens cols n ngens shift mask total out rep len count seen todo x i cursor first last) : Fin gens.length :=
  ⟨i.toNat, by have := s.index_hi; have := s.setup.generator_count; have := s.index_lo; lia⟩

@[simp] theorem Scanning.index_value (s : Scanning gens cols n ngens shift mask total out rep len count seen todo x i cursor first last) : ((s.index).val : Int) = i :=
  Int.toNat_of_nonneg s.index_lo

theorem Scanning.image (s : Scanning gens cols n ngens shift mask total out rep len count seen todo x i cursor first last) :
    productPrefix cols (i*n+1) x n = ((generator gens n s.index (vertex n x)).val : Int) := by
  have coordinate := vertex_value (Int.le_of_lt s.point_lo) s.point_hi
  simpa only [s.index_value, coordinate] using product_image s.setup.domain.toMatrixInput s.setup.columns s.index (vertex n x)

section

variable (s : Scanning gens cols n ngens shift mask total out rep len count seen todo x i cursor first last)
  {y : Int} {after : List Int} {b : Bool}
  (oldWords : Seen.Words seen) (newWords : Seen.Words after)
  (image : y = productPrefix cols (i*n+1) x n)
  (updated : _is_new_mod2__inbounds!.ensures y seen after 6 63 b)

include s oldWords newWords image updated in
theorem Scanning.visit :
    let queue := if b then todo ++ [y] else todo
    ∃ settled found, Work gens n out rep (if b then len+1 else len) (if b then count+1 else count)
      after queue (remaining queue x (i+1)) settled found ∧ vertex n x ∈ found := by
  obtain ⟨settled, found, w, active⟩ := s.state
  let source := vertex n x
  let target := generator gens n s.index source
  have sx : (source.val : Int) = x := vertex_value (Int.le_of_lt s.point_lo) s.point_hi
  have ty : (target.val : Int) = y := s.image.symm.trans image.symm
  have yn : target.val = y.toNat := by rw [← ty, Int.toNat_natCast]
  have cap := w.capacity
  have bound : 0 ≤ y ∧ y < 64*seen.length := by
    rw [← ty]
    exact ⟨by lia, by exact_mod_cast lt_of_lt_of_le target.isLt cap⟩
  have change := bitChange_of_spec oldWords newWords bound.1 bound.2 updated.2
  have fresh : b = true ↔ Seen.marked seen y.toNat = false := by
    rw [updated.1.2, decide_eq_true_eq, Seen.absent oldWords bound.1 bound.2]
    cases Seen.marked seen y.toNat <;> decide
  have before : Work gens n out rep len count seen todo (remaining todo source.val s.index.val) settled found := by
    simpa only [sx, s.index_value] using w
  have event := Work.visit source s.index s.setup.domain before active (by have := s.point_lo; lia) s.single_queue b
    (show BitChange seen after target.val by rwa [yn]) (show b = true ↔ Seen.marked seen target.val = false by rwa [yn])
  refine ⟨settled, insert target found, ?_, Finset.mem_insert_of_mem active⟩
  change Work _ _ _ _ _ _ _ _ (remaining _ _ _) _ _ at event
  simpa only [← ty, sx, s.index_value] using event

include s oldWords newWords image updated in
theorem Scanning.to_frontier (done : cursor = last) :
    Frontier gens cols n ngens shift mask total out rep (if b then len+1 else len) (if b then count+1 else count)
      after (if b then todo ++ [y] else todo) := by
  obtain ⟨settled, found, w, _⟩ := s.visit oldWords newWords image updated
  refine ⟨s.setup, settled, found, w.reschedule ?_⟩
  rintro v g (queued | ⟨_, unscanned⟩)
  · exact queued
  · have lastIndex := s.endAt
    have current := s.current
    have bound := (mem_irange.mp (index_in_range g)).2
    have size := s.setup.generator_count
    lia

include s oldWords newWords image updated in
theorem Scanning.advance (more : cursor ≠ last) :
    Scanning gens cols n ngens shift mask total out rep (if b then len+1 else len) (if b then count+1 else count)
      after (if b then todo ++ [y] else todo) x (cursor+1) (cursor+1) first last := by
  have current := s.current
  have bounds := s.index_hi
  have lower := s.index_lo
  have upper := s.endAt
  obtain ⟨settled, found, w, active⟩ := s.visit oldWords newWords image updated
  exact ⟨s.setup, by lia, by lia, rfl, s.startAt, s.endAt, s.point_lo, s.point_hi,
    ⟨settled, found, current ▸ w, active⟩, fun only => by have := s.setup.generator_count; lia⟩

end
end Orbmod2.Algorithm
