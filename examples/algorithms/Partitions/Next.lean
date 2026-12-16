/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Program
import Partitions.NextFacts

open Vjl Vjl.Logic

namespace Partitions

open NextFacts

theorem _next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.entry.proof : _next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.entry.Obligations := by
  vjl_vc
  exact start pre

theorem _next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.proof : _next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.Obligations := by
  vjl_vc
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.post(false,depth_2,t_2,s_2)» => exact finish inv (by assumption)
  all_goals
    have positive : 0 < depth_2 := by assumption
    have T := frame inv positive
  all_goals try subst_vars
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.inv.loop1» => exact (pop inv positive (Or.inl (by assumption))).1
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.inv.loop1.2» => exact (pop inv positive (Or.inr (by assumption))).1
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.measure.loop1» =>
    apply Measure.lt_of_lt_after []
    simpa using (pop inv positive (Or.inl (by assumption))).2
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.measure.loop1.2» =>
    apply Measure.lt_of_lt_after []
    simpa using (pop inv positive (Or.inr (by assumption))).2
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.pre._max_sum__vec_i64__vec_i64__vec_i64__i64__i64__i64__inbounds» => exact sum_input inv positive (by assumption)
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.pre._descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!» =>
    refine ⟨by simp only [Obl, and_true]; and_intros <;> assumption, ?_⟩
    exact ready inv positive rfl (by lia) (by lia) (lowered_pop lev cnt (by assumption))
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.pre._descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.2» =>
    refine ⟨by simp only [Obl, and_true]; and_intros <;> assumption, ?_⟩
    exact ready inv positive (by simp) (by lia) (by lia) (lowered_set T (by assumption))
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.post(true,_)» =>
    have some : res.fst = true := by assumption
    have advanced := (after inv positive (lowered_pop lev cnt (by assumption)) (by assumption)).2.1 some
    rwa [some] at advanced
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.post(true,_).2» =>
    have some : res.fst = true := by assumption
    have advanced := (after inv positive (lowered_set T (by assumption)) (by assumption)).2.1 some
    rwa [some] at advanced
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.inv.loop1.3» =>
    have none : res.fst = false := Bool.eq_false_iff.mpr (by assumption)
    exact (after inv positive (lowered_pop lev cnt (by assumption)) (by assumption)).1 none
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.inv.loop1.4» =>
    have none : res.fst = false := Bool.eq_false_iff.mpr (by assumption)
    exact (after inv positive (lowered_set T (by assumption)) (by assumption)).1 none
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.measure.loop1.3» =>
    apply Measure.lt_of_lt_after []
    simpa using (after inv positive (lowered_pop lev cnt (by assumption)) (by assumption)).2.2
  case «_next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.measure.loop1.4» =>
    apply Measure.lt_of_lt_after []
    simpa using (after inv positive (lowered_set T (by assumption)) (by assumption)).2.2
  all_goals
    have max := i64_max
    have min := i64_min
    have d_lo := T.d_lo
    have lev_hi := T.lev_hi
    have cnt_hi := T.cnt_hi
    have l_lo := T.l_lo
    have l_hi := T.l_hi
    have l_w := T.l_w
    have a_lo := T.a_lo
    have a_hi := T.a_hi
    have value := T.value
    have t_lo := T.t_lo
    have s_lo := T.s_lo
    have count := T.count
    have used_lo := T.used_lo
    have rest := T.rest
    have total := T.total
    have slack := T.slack
    simp only [IntTy.InRange] at *
    first | lia | (constructor <;> lia)

end Partitions
