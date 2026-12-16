/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import FrequencyNormalisation.Pool

open Vjl Vjl.Logic

namespace FrequencyNormalisation

structure UpperLoop (counts : List Int) (total r budget i : Int) (result : List Int) : Prop where
  lo : 0 ≤ i
  hi : i ≤ counts.length
  length : result.length = counts.length
  entries : ∀ j : Int, 1 ≤ j → j ≤ i → result⟦j⟧ = upperBound counts⟦j⟧ total r budget

structure TicketsLoop (counts : List Int) (total r budget i : Int) (tickets : List Ticket) : Prop where
  lo : 0 ≤ i
  hi : i ≤ counts.length
  value : tickets = ticketsFor counts total r budget i

structure TicketRowLoop (counts : List Int) (total r budget i c j upper : Int)
    (tickets : List Ticket) : Prop where
  index_lo : 1 ≤ i
  index_hi : i ≤ counts.length
  count_eq : c = counts⟦i⟧
  upper_eq : upper = upperBound c total r budget
  lo : lowerBound c total r budget ≤ j
  hi : j ≤ upper
  value : tickets = ticketsFor counts total r budget (i - 1) ++ rowTickets c total r budget i j

def ticketSide (xs : List Ticket) (p : Ticket) (lower : Bool) :=
  xs.filter fun t => if lower then decide (Ticket.key t < Ticket.key p) else decide (Ticket.key p < Ticket.key t)

structure MedianGroups (xs ms : List Ticket) : Prop where
  length : ms.length = xs.length / 5
  member : ∀ m ∈ ms, m ∈ xs
  balance : MedianBalance xs ms

structure MedianLoop (xs : List Ticket) (i : Int) (ms : List Ticket) : Prop where
  processed : i = 5 * ms.length
  hi : i ≤ xs.length
  member : ∀ m ∈ ms, m ∈ xs
  balance : MedianBalance (xs.take i.toNat) ms

structure DecrementLoop (upper : List Int) (xs : List Ticket) (p : Ticket) (i : Int)
    (allocation : List Int) : Prop where
  lo : 0 ≤ i
  hi : i ≤ xs.length
  value : allocation = allocated upper (xs.take i.toNat) p

vjl_spec frequency_normalisation

vjl_spec frequency_totals
  requires ∀ c ∈ counts, 0 ≤ c
  ensures result = (activeRows counts, counts.sum, ())

vjl_scan_loop frequency_totals.loop1 over counts at i
  invariant fun seen => r = activeRows seen ∧ total = seen.sum

vjl_spec frequency_window
  requires RowBounds c total r budget
  ensures result.1 = lowerBound c total r budget ∧ result.2.1 = upperBound c total r budget

vjl_spec frequency_upper returns fresh
  requires Prepared counts total r budget
  ensures result = upperBounds counts total r budget

vjl_loop frequency_upper.loop1 fresh allocation
  invariant UpperLoop counts total r budget i allocation
  decreasing (counts.length : Int) - i

vjl_spec frequency_excess
  requires IntTy.i64.InRange (upper.sum - budget)
  ensures result = upper.sum - budget

vjl_scan_loop frequency_excess.loop1 over upper at i
  invariant fun seen => excess = seen.sum - budget

vjl_spec frequency_tickets returns fresh
  requires Prepared counts total r budget
  ensures result = allTickets counts total r budget

vjl_loop frequency_tickets.loop1 fresh tickets
  invariant TicketsLoop counts total r budget i tickets
  decreasing (counts.length : Int) - i, 0

vjl_loop frequency_tickets.loop2 fresh tickets
  invariant TicketRowLoop counts total r budget i c j upper tickets
  decreasing (counts.length : Int) - i, 1 + upper - j

vjl_spec frequency_select
  requires TicketInput tickets ∧ 1 ≤ rank ∧ rank ≤ tickets.length
  ensures Ticket.Ranked tickets rank result
  decreasing 2 * tickets.length + 1

vjl_spec frequency_pivot
  requires TicketInput tickets ∧ 0 < tickets.length
  ensures result ∈ tickets ∧ BalancedSplit tickets result
  decreasing 2 * tickets.length

vjl_spec ticket_medians returns fresh
  requires TicketInput tickets
  ensures MedianGroups tickets result

vjl_loop ticket_medians.loop1 fresh medians
  invariant MedianLoop tickets i medians
  decreasing (tickets.length : Int) - i

vjl_spec ticket_before
  requires Ticket.valid a ∧ Ticket.valid b
  ensures result = decide (Ticket.key a < Ticket.key b)

vjl_spec ticket_min
  requires Ticket.valid a ∧ Ticket.valid b
  ensures result = Ticket.least a b ∧ Ticket.valid result

vjl_spec ticket_max
  requires Ticket.valid a ∧ Ticket.valid b
  ensures result = Ticket.greatest a b ∧ Ticket.valid result

vjl_spec ticket_median5
  requires Ticket.valid a ∧ Ticket.valid b ∧ Ticket.valid c ∧ Ticket.valid d ∧ Ticket.valid e
  ensures result = Ticket.median5 a b c d e

vjl_spec ticket_partition returns fresh
  requires TicketInput tickets ∧ Ticket.valid pivot
  ensures result = ticketSide tickets pivot lower

vjl_scan_loop ticket_partition.loop1 fresh part over tickets at i
  invariant fun seen => part = ticketSide seen pivot lower

vjl_spec frequency_decrement returns fresh
  requires TicketInput tickets ∧ TicketRows upper tickets ∧ Ticket.valid pivot
  ensures result = allocated upper tickets pivot

vjl_loop frequency_decrement.loop1 fresh allocation
  invariant DecrementLoop upper tickets pivot i allocation
  decreasing (tickets.length : Int) - i

vjl_program

end FrequencyNormalisation
