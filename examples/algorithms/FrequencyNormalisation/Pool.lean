/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.FrequencyNormalisation
import Vjl.Proof.VectorGrowth
import FrequencyNormalisation.Window
import FrequencyNormalisation.Ticket

open Vjl Vjl.Logic Finset

namespace FrequencyNormalisation

def ticketCapacity : Int := 281508828294521375

set_option maxRecDepth 4096 in
theorem ticketCapacity_growth :
    (ArrayGrowth.capacityAfter 141 : Int) = ticketCapacity ∧
    ticketCapacity ≤ (IntTy.i64.max - 2) / 32 ∧
    (IntTy.i64.max - 2) / 32 < (ArrayGrowth.nextCapacity ticketCapacity.toNat : Int) := by
  decide

def activeRows (counts : List Int) : Int :=
  (counts.filter (fun c => decide (0 < c))).length

def lowerBound (c total r budget : Int) : Int :=
  if c = 0 then 0 else Window.lower budget r total c

def upperBound (c total r budget : Int) : Int :=
  if c = 0 then 0 else Window.upper budget r total c

def upperBounds (counts : List Int) (total r budget : Int) : List Int :=
  counts.map (fun c => upperBound c total r budget)

def makeTicket (row level c : Int) : Ticket :=
  (row, level, level ^ c.toNat, (level - 1) ^ c.toNat, ())

def rowTickets (c total r budget row stop : Int) : List Ticket :=
  (irange (lowerBound c total r budget + 1) stop).map (fun j => makeTicket row j c)

def ticketsFor (counts : List Int) (total r budget rows : Int) : List Ticket :=
  (irange 1 rows).flatMap fun i =>
    rowTickets counts⟦i⟧ total r budget i (upperBound counts⟦i⟧ total r budget)

def allTickets (counts : List Int) (total r budget : Int) : List Ticket :=
  ticketsFor counts total r budget counts.length

def decrement (pivot : Ticket) (allocation : List Int) (t : Ticket) : List Int :=
  if Ticket.key pivot < Ticket.key t then allocation
  else allocation⟦Ticket.row t ↦ allocation⟦Ticket.row t⟧ - 1⟧

def allocated (upper : List Int) (tickets : List Ticket) (pivot : Ticket) : List Int :=
  tickets.foldl (decrement pivot) upper

theorem lower_positive {c T r M : Int} (hc : 0 < c) : 1 ≤ lowerBound c T r M := by
  simp [lowerBound, Window.lower, hc.ne']

theorem lower_nonnegative (c T r M : Int) : 0 ≤ lowerBound c T r M := by
  unfold lowerBound Window.lower
  split <;> first | decide | exact (by decide : (0 : Int) ≤ 1).trans (le_max_left ..)

structure RowBounds (c total r budget : Int) : Prop where
  nonnegative : 0 ≤ c
  total_pos : 0 < total
  ordered : lowerBound c total r budget ≤ upperBound c total r budget
  upper_le : upperBound c total r budget ≤ budget

structure Prepared (counts : List Int) (total r budget : Int) : Prop where
  rows : ∀ c ∈ counts, RowBounds c total r budget
  total_width : ((allTickets counts total r budget).length : Int) ≤ ticketCapacity
  excess_nonneg : 0 ≤ (upperBounds counts total r budget).sum - budget
  excess_le : (upperBounds counts total r budget).sum - budget ≤ (allTickets counts total r budget).length

structure TicketInput (xs : List Ticket) : Prop where
  bounded : (xs.length : Int) ≤ ticketCapacity
  valid : ∀ t ∈ xs, Ticket.valid t

structure TicketRows (upper : List Int) (xs : List Ticket) : Prop where
  nonnegative : ∀ a ∈ upper, 0 ≤ a
  indices : ∀ t ∈ xs, 1 ≤ Ticket.row t ∧ Ticket.row t ≤ upper.length

theorem activeRows_spec (xs : List Int) : Specs.positive_rows xs = activeRows xs := by
  change ((irange 1 xs.length).map (fun i => if xs⟦i⟧ > 0 then (1 : Int) else 0)).sum = _
  rw [map_eachindex xs (fun c => if c > 0 then (1 : Int) else 0)]
  induction xs with
  | nil => rfl
  | cons c xs ih =>
    by_cases h : 0 < c <;> simp [activeRows, h] at ih ⊢ <;> lia

theorem ticketsFor_succ (counts : List Int) (T r M i : Int) (lo : 0 ≤ i) :
    ticketsFor counts T r M (i+1) =
      ticketsFor counts T r M i ++ rowTickets counts⟦i+1⟧ T r M (i+1) (upperBound counts⟦i+1⟧ T r M) := by
  unfold ticketsFor
  rw [irange_snoc (by lia : 1 ≤ i+1)]
  simp

theorem rowTickets_succ (c T r M i j : Int) (lo : lowerBound c T r M ≤ j) :
    rowTickets c T r M i (j+1) = rowTickets c T r M i j ++ [makeTicket i (j+1) c] := by
  unfold rowTickets
  rw [irange_snoc (by lia)]
  simp

theorem ticketsFor_mono (counts : List Int) (T r M : Int) {i j : Int} (lo : 0 ≤ i) (hi : i ≤ j) :
    (ticketsFor counts T r M i).length ≤ (ticketsFor counts T r M j).length := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, j = i + k := ⟨(j-i).toNat, by lia⟩
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ, ← add_assoc, ticketsFor_succ _ _ _ _ _ (by lia), List.length_append]
    apply Nat.le_trans (ih (by lia))
    lia

theorem ticket_room {counts : List Int} {T r M i c j : Int} (prepared : Prepared counts T r M)
    (lo : 1 ≤ i) (hi : i ≤ counts.length) (hcount : c = counts⟦i⟧)
    (lj : lowerBound c T r M ≤ j) (ju : j < upperBound c T r M) :
    (((ticketsFor counts T r M (i-1) ++ rowTickets c T r M i j).length : Nat) : Int) <
      min ticketCapacity IntTy.i64.max := by
  have size := ticketsFor_mono counts T r M (by lia : 0 ≤ i) hi
  have all := prepared.total_width
  change ((ticketsFor counts T r M counts.length).length : Int) ≤ ticketCapacity at all
  have hrow := ticketsFor_succ counts T r M (i-1) (by lia)
  rw [show i - 1 + 1 = i by lia, ← hcount] at hrow
  rw [hrow, List.length_append] at size
  simp only [rowTickets, List.length_map, length_irange] at size ⊢
  change _ < ticketCapacity
  simp only [List.length_append, List.length_map, length_irange]
  lia

def spent (xs : List Ticket) (p : Ticket) (i : Int) : Nat :=
  ((Ticket.through xs p).filter (fun t => decide (Ticket.row t = i))).length

@[simp] theorem decrement_length (p t : Ticket) (upper : List Int) :
    (decrement p upper t).length = upper.length := by
  unfold decrement
  split <;> simp

@[simp] theorem allocated_length (upper : List Int) (xs : List Ticket) (p : Ticket) :
    (allocated upper xs p).length = upper.length := by
  induction xs generalizing upper with
  | nil => rfl
  | cons a xs ih => exact (ih (decrement p upper a)).trans (decrement_length ..)

theorem allocated_at (upper : List Int) (xs : List Ticket) (p : Ticket) (i : Int)
    (ilo : 1 ≤ i) (ihi : i ≤ upper.length)
    (indices : ∀ t ∈ xs, 1 ≤ Ticket.row t ∧ Ticket.row t ≤ upper.length) :
    (allocated upper xs p)⟦i⟧ = upper⟦i⟧ - spent xs p i := by
  induction xs generalizing upper with
  | nil => simp [allocated, spent, Ticket.through]
  | cons a xs ih =>
    have index := indices a (by simp)
    have tail (t) (ht : t ∈ xs) := indices t (List.mem_cons_of_mem _ ht)
    change (allocated (decrement p upper a) xs p)⟦i⟧ = _
    rw [ih _ (by simpa using ihi) (by simpa using tail)]
    by_cases expensive : Ticket.key p < Ticket.key a
    · simp [decrement, spent, Ticket.through, expensive, not_le_of_gt expensive]
    · have affordable := le_of_not_gt expensive
      by_cases same : Ticket.row a = i
      · simp [decrement, expensive, Vjl.idx_set, same, spent, Ticket.through, affordable]
        lia
      · have different : i.toNat - 1 ≠ (Ticket.row a).toNat - 1 := by lia
        simp [decrement, expensive, Vjl.idx_set, different, spent, Ticket.through, affordable, same]

theorem allocation_lower_bound {upper : List Int} {xs : List Ticket} (p : Ticket) (i : Int)
    (n : Nat) (size : (xs.length : Int) ≤ ticketCapacity)
    (rows : TicketRows upper xs) (ilo : 1 ≤ i) (ihi : i ≤ upper.length) :
    -ticketCapacity ≤ (allocated upper (xs.take n) p)⟦i⟧ := by
  rw [allocated_at _ _ _ _ ilo ihi (fun t ht => rows.indices t ((List.take_sublist n xs).subset ht))]
  have used : spent (xs.take n) p i ≤ xs.length :=
    (List.filter_sublist.trans (List.filter_sublist.trans (List.take_sublist n xs))).length_le
  have start := rows.nonnegative _ (Vjl.idx_mem ilo ihi)
  lia

end FrequencyNormalisation
