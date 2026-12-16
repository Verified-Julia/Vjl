/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Invariants
import Orbmod2.ScanStep

open Vjl Vjl.Logic

namespace Orbmod2.Algorithm

private theorem Scanning.image_bounds {gens cols n ngens shift mask total out rep len count seen todo x i cursor first last}
    (s : Scanning gens cols n ngens shift mask total out rep len count seen todo x i cursor first last) :
    0 < productPrefix cols (i*n+1) x n ∧ productPrefix cols (i*n+1) x n < (2 : Int)^n.toNat := by
  rw [s.image]
  let target := generator gens n s.index (vertex n x)
  change 0 < (target.val : Int) ∧ (target.val : Int) < _
  refine ⟨?_, by exact_mod_cast target.isLt⟩
  have value := vertex_value (Int.le_of_lt s.point_lo) s.point_hi
  have pos := s.point_lo
  exact_mod_cast s.setup.domain.nonzero_image s.index (vertex n x) (by lia)

private theorem discovery_decreases (total count : Int) (length : Nat) (room : count+1 ≤ total)
    (next before : Nat) :
    Measure.Lt [0, (2*(total-(count+1))+((length : Int)+1)).toNat, next]
      [0, (2*(total-count)+(length : Int)).toNat, before] := by
  exact Measure.lt_of_lt_after [0] (by lia)

private theorem Scanning.addresses {gens cols n ngens shift mask total out rep len count seen todo x i cursor first last}
    (s : Scanning gens cols n ngens shift mask total out rep len count seen todo x i cursor first last) :
    IntTy.i64.InRange (i*n) ∧ IntTy.i64.InRange (i*n+1) ∧
      0 ≤ n ∧ n ≤ 63 ∧ 1 ≤ i*n+1 ∧ i*n+1+n-1 ≤ cols.length := by
  have address := column_index s.setup.domain.toMatrixInput s.setup.columns s.index
  rw [s.index_value] at address
  have lower : IntTy.i64.min ≤ 0 := by decide
  have nlo := s.setup.domain.dimension_lo
  have nhi := s.setup.domain.dimension_hi
  exact ⟨⟨by lia, by lia⟩, ⟨by lia, by lia⟩, nlo, nhi, by lia, by lia⟩

private theorem Scanning.bit_address {gens cols n ngens shift mask total out rep len count seen todo x i cursor first last}
    (s : Scanning gens cols n ngens shift mask total out rep len count seen todo x i cursor first last)
    {y : Int} (image : y = productPrefix cols (i*n+1) x n) :
    0 < y ∧ y < 64*seen.length := by
  obtain ⟨_, _, w, _⟩ := s.state
  have capacity : (2 : Int)^n.toNat ≤ 64*seen.length := by exact_mod_cast w.capacity
  rw [image]
  exact ⟨s.image_bounds.1, s.image_bounds.2.trans_le capacity⟩

private theorem Scanning.push_bounds {gens cols n ngens shift mask total out rep len count seen todo x i cursor first last}
    (s : Scanning gens cols n ngens shift mask total out rep len count seen todo x i cursor first last)
    {after y} (words : Seen.Words seen) (newWords : Seen.Words after)
    (image : y = productPrefix cols (i*n+1) x n)
    (added : _is_new_mod2__inbounds!.ensures y seen after 6 63 true) :
    (todo.length : Int) < (todoLimit : Int) ∧ IntTy.u128.InRange (count+1) ∧
      IntTy.u64.InRange (len+1) ∧ count+1 ≤ total := by
  obtain ⟨settled, found, pushed, _⟩ := s.visit words newWords image added
  have counts := pushed.count_bound
  change count+1 ≤ (2 : Int)^n.toNat ∧ len+1 ≤ (2 : Int)^n.toNat at counts
  have queue := pushed.todo_count_fits s.setup.domain
  change (todo ++ [y]).length ≤ todoLimit at queue
  simp only [List.length_append, List.length_singleton] at queue
  have space : (2 : Int)^n.toNat ≤ (2 : Int)^63 := by
    exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by have := s.setup.domain.dimension_hi; lia : n.toNat ≤ 63)
  refine ⟨by lia, ⟨?_, (counts.1.trans space).trans (by decide)⟩,
    ⟨?_, (counts.2.trans space).trans (by decide)⟩, s.setup.point_count ▸ counts.1⟩
  · exact (show count+1 = _ from pushed.count_eq) ▸ Int.natCast_nonneg (settled ∪ found).card
  · exact (show len+1 = _ from pushed.length_eq) ▸ Int.natCast_nonneg found.card

theorem orbmod2.loop2.proof : orbmod2.loop2.Obligations := by
  vjl_vc
  all_goals try unfold Obl
  all_goals
    rename Scanning gens packed n ngens chunk_shift chunk_mask total _ next orb_len seen_cnt seen todo x
      i_next.1 i_next.2.1 i_iter.1 i_iter.2.1 => scan
  case «orbmod2.loop2.overflow.mul(i_next,n)» => exact scan.addresses.1
  case «orbmod2.loop2.overflow.add(i_next,n)» => exact scan.addresses.2.1
  case «orbmod2.loop2.pre._matact_mod2__vec_u64__i64__u64__i64__inbounds» => exact scan.addresses.2.2
  case «orbmod2.loop2.goal» => exact (scan.bit_address (y := res) ‹_›).1.ne' ‹_›
  case «orbmod2.loop2.pre._is_new_mod2__inbounds!» =>
    exact ⟨rfl, rfl, (scan.bit_address (y := res) ‹_›).2⟩
  case «orbmod2.loop2.overflow.add(i_next)» | «orbmod2.loop2.overflow.add(i_next).2» =>
    have lower := (show IntTy.i64.InRange i_next.2.1 from ‹_›).1
    have upper := (show IntTy.i64.InRange ngens from ‹_›).2
    have cursor := scan.current
    have bound := scan.index_hi
    exact ⟨by lia, by lia⟩
  case «orbmod2.loop2.measure.loop1.2» | «orbmod2.loop2.measure.loop2.2» =>
    have cursor := scan.current
    have bound := scan.index_hi
    refine Measure.lt_of_lt_after [0, _] ?_
    lia
  all_goals
    rename _ = productPrefix packed (i_next.1*n+1) x n => image
    rename _is_new_mod2__inbounds!.ensures _ seen seen' 6 63 res => updated
    first | rw [‹res = true›] at updated | rw [Bool.eq_false_iff.mpr ‹res ≠ true›] at updated
  case «orbmod2.loop2.inv.loop1» | «orbmod2.loop2.inv.loop1.2» =>
    try (have bounds := scan.push_bounds ‹_› ‹_› image updated; vjl_unwrap)
    exact scan.to_frontier ‹_› ‹_› image updated ‹_›
  case «orbmod2.loop2.inv.loop2» | «orbmod2.loop2.inv.loop2.2» =>
    try (have bounds := scan.push_bounds ‹_› ‹_› image updated; vjl_unwrap)
    exact scan.advance ‹_› ‹_› image updated ‹_›
  all_goals have bounds := scan.push_bounds ‹_› ‹_› image updated
  case «orbmod2.loop2.overflow(todo)» => exact lt_of_lt_of_le bounds.1 (by decide)
  case «orbmod2.loop2.measure.loop1» | «orbmod2.loop2.measure.loop2» =>
    vjl_unwrap
    simp only [List.length_append, List.length_singleton, Nat.cast_add, Nat.cast_one]
    exact discovery_decreases total seen_cnt todo.length bounds.2.2.2 _ _

end Orbmod2.Algorithm
