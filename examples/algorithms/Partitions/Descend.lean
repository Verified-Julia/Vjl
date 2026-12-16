/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Program
import Partitions.DescendFacts

open Vjl Vjl.Logic

namespace Partitions

theorem _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.entry.proof : _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.entry.Obligations := by
  vjl_vc
  exact descend_start pre

theorem _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop3.proof : _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop3.Obligations := by
  vjl_vc
  all_goals
    have range := descend_fill_range inv
    have found_eq : found = true := DescendFill.found_eq inv
    subst found_eq
    have max := i64_max
    have min := i64_min
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop3.inv.loop1» =>
    simp only [decide_true]
    exact descend_fill_done inv (by assumption)
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop3.inv.loop3» =>
    simp only [decide_true]
    exact descend_fill_step inv (by assumption)
  all_goals
    first
    | (apply Measure.lt_of_lt_after [0]; lia)
    | (apply Measure.lt_of_lt_after [0, _, _]; lia)
    | vjl_lia

theorem _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.proof : _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.Obligations := by
  vjl_vc
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.post(_,depth_2,t_2,s_2)» =>
    have found_eq : found = true := DescendOuter.found_eq inv
    subst found_eq
    simp only [decide_true]
    exact descend_outer_done inv (by assumption)
  all_goals
    have range := descend_outer_range inv (by assumption)
    have found_eq := range.2.2.2.2.2.2.2
    subst found_eq
    have i64_hi := i64_max
    have i64_lo := i64_min
    have ms_t := inRange_idx (xs := minsums) (i := t_2) minsums_elems range.1 range.2.1
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.bounds.minsums[t_2]» => constructor <;> lia
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.overflow.sub(s_2,minsums,t_2)» =>
    simp only [IntTy.InRange] at *
    constructor <;> lia
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.pre._search_down__vec_i64__i64__i64__inbounds» => refine ⟨?_, ?_, ?_⟩ <;> lia
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.post(false,depth_2,t_2,s_2)» =>
    exact descend_outer_stuck inv (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption)
  all_goals
    have level : 1 ≤ res := by vjl_lia
    have choice := descend_choice_range (l := res) inv (by assumption) level (by assumption)
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.post(false,depth_2,t_2,s_2).2» =>
    exact descend_outer_infeasible inv (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (Or.inl (by assumption))
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.post(false,depth_2,t_2,s_2).3» =>
    exact descend_outer_infeasible inv (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by assumption) (Or.inr (by assumption))
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.inv.loop2» =>
    simp only [decide_true]
    exact descend_bisect_enter inv (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by lia) (by lia) (Int.le_refl _) (by assumption)
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1.inv.loop2.2» =>
    simp only [decide_true]
    exact descend_bisect_enter inv (by assumption) (by assumption) (by assumption) (by assumption)
      (by assumption) (by lia) (by lia) (by lia) (by lia)
  all_goals
    have C_l := inRange_idx (xs := C) (i := res) C_elems level (by have := choice.1; vjl_lia)
    have C_n := inRange_idx (xs := C) (i := res + 1) C_elems (by vjl_lia) choice.1
    simp only [IntTy.InRange] at *
    first
    | (apply Measure.lt_of_lt_after [0, _]; lia)
    | lia

theorem _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.proof : _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.Obligations := by
  vjl_vc
  all_goals
    have range := descend_bisect_range inv
    have found_eq := range.1
    subst found_eq
    obtain ⟨-, lo_lo, order, hi_t, l_lo, C_len, w_len, mins_len, t_hi, s_lo, k_eq, depth_lo, room, lengths, double,
      product⟩ := range
    have i64_hi := i64_max
    have i64_lo := i64_min
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.pre._max_sum__vec_i64__vec_i64__vec_i64__i64__i64__i64__inbounds» =>
    exact descend_bisect_sum_input inv
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.post(false,depth_2,t_2,s_2)» =>
    exact descend_bisect_exceeds inv (by assumption) (by assumption) (by assumption)
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.inv.loop3» =>
    simp only [decide_true]
    exact descend_fill_start inv (by assumption) (by assumption) (by assumption)
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.inv.loop1» =>
    have big := Int.le_max_left (k - t_2 + lo) (k - t_2 + 1 - 1)
    lia
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.measure.loop1» =>
    have big := Int.le_max_left (k - t_2 + lo) (k - t_2 + 1 - 1)
    lia
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.measure.loop3» =>
    apply Measure.lt_of_lt_after [0, _]
    lia
  all_goals
    simp only [IntTy.InRange] at hi_range s_2_range lev_len x_len
    first
    | (have step : lo < hi := by assumption
       have halved := double step
       have half := half_shift (lo + hi + 1) (by vjl_lia) (by vjl_lia)
       simp only [half] at *
       have mid := product ((lo + hi + 1) / 2) (by vjl_lia) (by vjl_lia))
    | (have at_lo := product lo (Int.le_refl _) order)
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.inv.loop2» =>
    simp only [decide_true]
    exact descend_bisect_up inv (by lia) (by lia) (by assumption)
  case «_descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2.inv.loop2.2» =>
    simp only [decide_true]
    exact descend_bisect_down inv (by lia) (by lia) (by assumption)
  all_goals
    first
    | (apply Measure.lt_of_lt_after [0, _, _]; lia)
    | vjl_lia

end Partitions
