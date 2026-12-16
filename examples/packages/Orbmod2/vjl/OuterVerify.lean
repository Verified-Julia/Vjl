/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Explore
import Orbmod2.Invariants

open Vjl Vjl.Logic

namespace Orbmod2.Algorithm

private theorem count_le_total {gens cols n ngens shift mask total out rep len count seen todo}
    (f : Frontier gens cols n ngens shift mask total out rep len count seen todo) : count ≤ total := by
  obtain ⟨_, _, w⟩ := f.state
  exact f.setup.point_count ▸ w.count_bound.1

theorem orbmod2.loop1.proof : orbmod2.loop1.Obligations := by
  vjl_vc
  all_goals simp only [Obl]
  all_goals
    rename Frontier gens packed n ngens chunk_shift chunk_mask total _ next orb_len seen_cnt seen todo => front
    have positive : 0 < ngens := by
      rw [front.setup.generator_count]
      exact_mod_cast List.length_pos_iff.mpr front.setup.domain.nonempty
  case «orbmod2.loop1.bounds(todo)» => exact fun empty => ‹¬todo.length = 0› (by simp [empty])
  case «orbmod2.loop1.overflow.sub(ngens)» =>
    have high := (show IntTy.i64.InRange ngens from ‹_›).2
    exact ⟨le_trans (by decide : IntTy.i64.min ≤ 0) (by lia), le_trans (by lia) high⟩
  case «orbmod2.loop1.inv.loop1» | «orbmod2.loop1.measure.loop1» =>
    exact (not_lt_of_ge (le_max_of_le_left (show 0 ≤ ngens-1 by lia)) ‹_›).elim
  case «orbmod2.loop1.inv.loop2» =>
    exact front.pop (fun empty => ‹¬todo.length = 0› (by simp [empty]))
  case «orbmod2.loop1.measure.loop2» =>
    have := count_le_total front
    have : 0 < todo.length := Nat.pos_of_ne_zero ‹_›
    rw [List.length_dropLast]
    exact Measure.lt_of_lt_after [0] (by lia)
  all_goals
    have empty : todo = [] := List.eq_nil_of_length_eq_zero (Classical.not_not.mp ‹_›)
    subst todo
    obtain ⟨visited, record⟩ := front.record
  case «orbmod2.loop1.overflow(res)» =>
    have fits := record.length_fits front.setup.domain
    simp only [List.length_append, List.length_cons, List.length_nil] at fits
    change (res.length : Int) < (resultLimit : Int)
    lia
  case «orbmod2.loop1.pre._check_seen_mod2» =>
    exact record.complete front.setup.domain ‹_› (‹seen_cnt = total›.trans front.setup.point_count)
  vjl_at "orbmod2.loop1.post" =>
    have done := record.full (‹seen_cnt = total›.trans front.setup.point_count)
    exact partition_of_settled front.setup.domain (done ▸ record.reports) record.encoded
  all_goals
    have unfinished : seen_cnt ≠ (2 : Int)^n.toNat := fun eq => ‹seen_cnt ≠ total› (eq.trans front.setup.point_count.symm)
  case «orbmod2.loop1.pre._find_next_after_mod2!» => exact record.scan front.setup.domain ‹_› unfinished
  all_goals
    have count_lo := (show IntTy.u128.InRange seen_cnt from ‹_›).1
    have count_hi := count_le_total front
    have bound : total ≤ (2 : Int)^63 := by
      rw [front.setup.point_count]
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) (by have := front.setup.domain.dimension_hi; lia)
    vjl_unwrap
  case «orbmod2.loop1.overflow(todo)» => decide
  case «orbmod2.loop1.inv.loop1.2» =>
    exact ⟨front.setup, visited, {vertex n res}, record.restart ‹_› ‹_› unfinished ‹_›⟩
  case «orbmod2.loop1.measure.loop1.2» =>
    have := count_le_total front
    have : seen_cnt < total := lt_of_le_of_ne this ‹_›
    change Measure.Lt [0, (2*(total-(seen_cnt+1))+1).toNat, 0] [0, (2*(total-seen_cnt)+0).toNat, 0]
    exact Measure.lt_of_lt_after [0] (by lia)

end Orbmod2.Algorithm
