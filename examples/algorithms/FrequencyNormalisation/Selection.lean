/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import FrequencyNormalisation.Program

open Vjl Vjl.Logic

namespace FrequencyNormalisation

section SelectionProof

open Ticket

theorem ticket_before.proof : ticket_before.Obligations := by
  vjl_auto2
  all_goals simp_all [Obl, key_lt_iff pre₁ pre₂, row, level, numerator, denominator]

theorem ticket_min.proof : ticket_min.Obligations := by
  vjl_auto2
  all_goals subst_vars; simp_all [Obl, least, minOn_eq_ite, ← not_lt]

theorem ticket_max.proof : ticket_max.Obligations := by
  vjl_auto2
  all_goals subst_vars; simp_all [Obl, greatest, maxOn_eq_ite, ← not_lt]

theorem ticket_median5.proof : ticket_median5.Obligations := by
  vjl_auto2 keep
  subst_vars
  rfl

theorem ticket_medians.proof : ticket_medians.Obligations := by
  vjl_auto2 [Vjl.forall_idx (p := valid)]
  case «ticket_medians.loop1.overflow(medians)» =>
    change (medians.length : Int) < ticketCapacity
    vjl_lia
  case «ticket_medians.loop1.inv.loop1.member» =>
    subst_vars
    simp only [List.mem_append, List.mem_singleton]
    rintro m (hm | rfl)
    · exact member _ hm
    · apply median5_of <;> apply Vjl.idx_mem <;> vjl_lia
  case «ticket_medians.entry.inv.loop1.balance» => exact balance_empty
  case «ticket_medians.loop1.inv.loop1.balance» =>
    have next := take_five tickets i (by vjl_lia) (by vjl_lia)
    subst_vars
    rw [next]
    exact balance_five balance _ _ _ _ _
  case «ticket_medians.loop1.post(medians).balance» => exact balance_prefix _ balance

private theorem side_length (xs : List Ticket) (p : Ticket) (lower : Bool) :
    (ticketSide xs p lower).length ≤ xs.length := by
  exact List.length_filter_le ..

private theorem side_inputs {xs : List Ticket} (p : Ticket) (lower : Bool) (input : TicketInput xs) :
    TicketInput (ticketSide xs p lower) := by
  refine ⟨le_trans (by exact_mod_cast side_length xs p lower) input.bounded, ?_⟩
  intro t ht
  apply input.valid
  exact (List.mem_filter.mp ht).1

theorem ticket_partition.proof : ticket_partition.Obligations := by
  vjl_scan [ticketSide, ticketCapacity, List.filter_singleton]

private theorem median_problem {xs ms : List Ticket} (input : TicketInput xs) (groups : MedianGroups xs ms)
    (many : ¬(xs.length : Int) < 5) : TicketInput ms ∧
    1 ≤ ((ms.length : Int) + 1).tdiv 2 ∧ ((ms.length : Int) + 1).tdiv 2 ≤ ms.length := by
  have size := input.bounded
  have len := groups.length
  rw [Int.tdiv_eq_ediv_of_nonneg (by lia)]
  exact ⟨⟨by lia, fun m hm => input.valid m (groups.member m hm)⟩, by lia, by lia⟩

theorem frequency_pivot.proof : frequency_pivot.Obligations := by
  vjl_auto2 keep
  case «frequency_pivot.entry.post(tickets)» =>
    exact ⟨Vjl.idx_mem (by vjl_lia) (by vjl_lia), small_split _ (by vjl_lia)⟩
  case «frequency_pivot.entry.pre.frequency_select» =>
    exact median_problem pre₁ ticket_medians_post ‹¬(tickets.length : Int) < 5›
  case «frequency_pivot.entry.post(res)» =>
    exact ⟨ticket_medians_post.member _ frequency_select_post.member,
      balanced_groups ticket_medians_post.length ticket_medians_post.balance frequency_select_post⟩

private theorem side_variant {xs : List Ticket} {p : Ticket} (hp : p ∈ xs) (lower : Bool) :
    Measure.Lt [2 * (ticketSide xs p lower).length + 1] [2 * xs.length + 1] := by
  have lt : (ticketSide xs p lower).length < xs.length := by
    cases lower <;> exact List.length_filter_lt_length_iff_exists.mpr ⟨p, hp, by simp⟩
  exact Measure.lt_of_lt_after [] (left := []) (right := []) (by lia)

theorem frequency_select.proof : frequency_select.Obligations := by
  vjl_auto2 keep
  all_goals subst_vars
  case «frequency_select.entry.pre.ticket_partition» => exact ⟨pre₁, pre₁.valid _ frequency_pivot_post₁⟩
  case «frequency_select.entry.pre.ticket_partition.2» => exact ⟨pre₁, pre₁.valid _ frequency_pivot_post₁⟩
  case «frequency_select.entry.pre.frequency_select» => exact ⟨side_inputs _ _ pre₁, pre₂, by vjl_lia⟩
  case «frequency_select.entry.pre.frequency_select.2» => exact ⟨side_inputs _ _ pre₁, by vjl_lia, by vjl_lia⟩
  case «frequency_select.entry.variant.frequency_select» => exact side_variant frequency_pivot_post₁ _
  case «frequency_select.entry.variant.frequency_select.2» => exact side_variant frequency_pivot_post₁ _
  case «frequency_select.entry.post(res)» => exact ranked_lower frequency_select_post
  case «frequency_select.entry.post(res).2» => exact ranked_upper frequency_select_post
  case «frequency_select.entry.post(res).3» =>
    refine ⟨frequency_pivot_post₁, lt_of_not_ge ‹¬rank ≤ _›, ?_⟩
    rw [← upper_offset]
    exact le_of_not_gt ‹¬rank > _›
  case «frequency_select.entry.overflow.sub(tickets,res)» | «frequency_select.entry.overflow.sub(rank,tickets,res)» =>
    have cap := pre₁.bounded
    have max : ticketCapacity ≤ IntTy.i64.max := by decide
    have min : IntTy.i64.min ≤ 0 := by decide
    have size := side_length tickets res_1 false
    constructor <;> lia

end SelectionProof

end FrequencyNormalisation
