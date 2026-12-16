/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Program
import Partitions.EntryFacts

open Vjl Vjl.Logic

namespace Partitions

set_option hygiene false in
local macro "prepare" : tactic =>
  `(tactic| have P := prepared pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post
    ‹CapOutput _ _ _ _ _ _ _ _ _› n_range)

theorem _in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.proof : _in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.Obligations := by
  vjl_vc
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre.lib_Base_Sort_searchsortedlast__vec_i64__i64» =>
    exact entry_search_input pre
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.overflow.add(res)» =>
    exact (entry_level_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.cond(res)» =>
    exact (entry_level_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).2.1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(res)» =>
    exact (entry_level_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).2.2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.overflow.add(res).2» =>
    exact (entry_level_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(res).2» =>
    exact (entry_level_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).2.2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre._capacities__vec_i64__vec_i64__i64__i64__vec_i64__vec_i64__vec_i64__i64!» =>
    exact ⟨by simp only [and_self], entry_cap_input pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post⟩
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.bounds.C'[C']» =>
    prepare
    exact P.nonempty
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.post(false)» =>
    prepare
    exact P.short _ (by assumption)
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.post(false).2» =>
    prepare
    exact P.unreachable _ (by assumption) (by assumption)
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre._max_sum_capped__vec_i64__vec_i64__i64__i64__type_i128» =>
    prepare
    exact P.max_input (by assumption)
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.post(false).3» =>
    prepare
    exact P.beyond _ (by assumption) (by assumption)
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre._capped_level__vec_i64__vec_i64__i64__i64__i128» =>
    prepare
    exact P.capped_input (by assumption)
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.overflow.add(k)» =>
    exact (entry_mins_alloc pre).1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.cond(k)» =>
    exact (entry_mins_alloc pre).2.1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(k)» =>
    exact (entry_mins_alloc pre).2.2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre._minsums__vec_i64__vec_i64__vec_i64__i64!» =>
    prepare
    exact ⟨by simp only [and_self], P.min_input (by assumption) (by assumption)⟩
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.cond(k).2» =>
    exact (entry_row_alloc pre).1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(k).2» =>
    exact (entry_row_alloc pre).2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.cond(k,res)» =>
    exact (entry_stack_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(k,res)» =>
    exact (entry_stack_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(k,res).2» =>
    exact (entry_stack_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre._in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!» =>
    prepare
    exact ⟨by simp only [and_self], P.search_input
      (fun _ => Classical.not_not.mp (by assumption))
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.post(res)» =>
    prepare
    have met := P.result (by assumption) ‹res = decide _›
    simp only [Bool.decide_eq_true]
    exact met
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre._max_sum_capped__vec_i64__vec_i64__i64__i64__type_i128.2» =>
    prepare
    exact P.max_input (by assumption)
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.post(false).4» =>
    prepare
    exact P.beyond _ (by assumption) (by assumption)
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre._capped_level__vec_i64__vec_i64__i64__i64__i128.2» =>
    prepare
    exact P.capped_input (by assumption)
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.overflow.add(k).2» =>
    exact (entry_mins_alloc pre).1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.cond(k).3» =>
    exact (entry_mins_alloc pre).2.1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(k).3» =>
    exact (entry_mins_alloc pre).2.2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre._minsums__vec_i64__vec_i64__vec_i64__i64!.2» =>
    prepare
    exact ⟨by simp only [and_self], P.min_input (by assumption) (by assumption)⟩
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.cond(k).4» =>
    exact (entry_row_alloc pre).1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(k).4» =>
    exact (entry_row_alloc pre).2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.cond(k,res).2» =>
    exact (entry_stack_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).1
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(k,res).3» =>
    exact (entry_stack_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.alloc(k,res).4» =>
    exact (entry_stack_alloc pre lib_Base_Sort_searchsortedlast__vec_i64__i64_post).2
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.pre._in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.2» =>
    prepare
    exact ⟨by simp only [and_self], P.search_input
      (fun zero => absurd zero (by assumption))
      (by assumption) (by assumption) (by assumption) (by assumption) (by assumption)⟩
  case «_in_partitions__vec_i64__i64__i64__vec_i64__vec_i64.entry.post(res).2» =>
    prepare
    have met := P.result (by assumption) ‹res = decide _›
    simp only [Bool.decide_eq_true]
    exact met

end Partitions
