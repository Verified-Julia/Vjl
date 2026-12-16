/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import FrequencyNormalisation.Program

open Vjl Vjl.Logic

namespace FrequencyNormalisation

theorem frequency_window.proof : frequency_window.Obligations := by
  vjl_auto2
  all_goals
    have budget_le := budget_range.2
    have lower_nonneg := lower_nonnegative c total r budget
    have floor_eq (x : Int) := Int.fdiv_eq_ediv_of_nonneg x total_pos.le
    have imin : IntTy.i64.min ≤ 0 := by decide
    simp only [Obl, lowerBound, upperBound, Window.lower, Window.upper, floor_eq, IntTy.InRange, min_def, max_def] at *
    split_ifs at * <;> lia

theorem frequency_totals.proof : frequency_totals.Obligations := by vjl_scan [activeRows]

theorem frequency_excess.proof : frequency_excess.Obligations := by vjl_scan

theorem frequency_upper.proof : frequency_upper.Obligations := by
  vjl_vc
  case «frequency_upper.loop1.pre.frequency_window» => exact pre.rows _ (Vjl.idx_mem ‹1 ≤ i + 1› ‹i + 1 ≤ _›)
  all_goals vjl_unfold <;> try vjl_close2
  case «frequency_upper.loop1.post(allocation)» =>
    apply list_ext_idx (by simpa [upperBounds] using length)
    intro j low high
    rw [show (upperBounds counts total r budget)⟦j⟧ = _ from idx_map _ low (by vjl_lia)]
    exact entries j low (by vjl_lia)

theorem frequency_tickets.proof : frequency_tickets.Obligations := by
  vjl_vc
  case «frequency_tickets.loop1.pre.frequency_window» => exact pre.rows _ (Vjl.idx_mem ‹1 ≤ i + 1› ‹i + 1 ≤ _›)
  all_goals vjl_unfold <;> try vjl_close2
  case «frequency_tickets.entry.inv.loop1.value» => rfl
  case «frequency_tickets.loop1.inv.loop2.hi» =>
    have limits := rows _ (Vjl.idx_mem ‹1 ≤ i + 1› ‹i + 1 ≤ _›)
    rw [frequency_window_post₁, frequency_window_post₂]
    exact limits.ordered
  case «frequency_tickets.loop1.inv.loop2.value» =>
    rw [frequency_window_post₁]
    simp [rowTickets, value, Obl]
    apply irange_empty
    vjl_lia
  case «frequency_tickets.loop1.post(tickets)» => simpa [allTickets, show i = counts.length by vjl_lia] using value
  case «frequency_tickets.loop2.overflow(tickets)» =>
    rw [value]
    exact ticket_room ⟨rows, total_width, excess_nonneg, excess_le⟩
      index_lo index_hi count_eq lo (by vjl_lia)
  case «frequency_tickets.loop2.inv.loop2.value» =>
    rw [rowTickets_succ _ _ _ _ _ _ lo, value, List.append_assoc]
    rfl
  case «frequency_tickets.loop2.inv.loop1.value» =>
    have endrow : j = upperBound c total r budget := by vjl_lia
    have complete := ticketsFor_succ counts total r budget (i - 1) (by vjl_lia)
    rw [Int.sub_add_cancel, ← count_eq] at complete
    simpa [endrow, complete] using value
  case «frequency_tickets.loop2.domain(c)» | «frequency_tickets.loop2.domain(c).2» =>
    exact count_eq ▸ (rows _ (Vjl.idx_mem index_lo index_hi)).nonnegative

theorem frequency_decrement.proof : frequency_decrement.Obligations := by
  vjl_auto2
  case «frequency_decrement.entry.inv.loop1.value» => rfl
  case «frequency_decrement.loop1.pre.ticket_before.2» => exact valid _ (Vjl.idx_mem ‹1 ≤ i + 1› ‹i + 1 ≤ _›)
  case «frequency_decrement.loop1.bounds.allocation[tickets,i]» =>
    simpa [value] using indices _ (Vjl.idx_mem ‹1 ≤ i + 1› ‹i + 1 ≤ _›)
  case «frequency_decrement.loop1.overflow.sub(allocation,tickets,i)» =>
    let row := Ticket.row tickets⟦i+1⟧
    have idx := indices _ (Vjl.idx_mem ‹1 ≤ i + 1› ‹i + 1 ≤ _›)
    have low := allocation_lower_bound pivot row i.toNat bounded
      (show TicketRows upper tickets from ⟨nonnegative, indices⟩) idx.1 idx.2
    rw [← value] at low
    have amax := allocation_elems _ (Vjl.idx_mem (by exact idx.1)
      (by simpa [value] using idx.2))
    have imin : IntTy.i64.min < -ticketCapacity := by decide
    change IntTy.i64.InRange (allocation⟦row⟧-1)
    constructor <;> have := amax.2 <;> lia
  case «frequency_decrement.loop1.post(allocation)» => simpa [Scan.finished ‹¬i < tickets.length›] using value
  case «frequency_decrement.loop1.inv.loop1.value» | «frequency_decrement.loop1.inv.loop1.2.value» =>
    rw [take_succ_idx tickets i lo (by vjl_lia)]
    simp only [allocated, List.foldl_append, List.foldl_cons, List.foldl_nil] at value ⊢
    subst_vars
    simp_all [Obl, decrement]

end FrequencyNormalisation
