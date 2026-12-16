/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import FrequencyNormalisation.Pool

open Vjl Vjl.Logic Finset

namespace FrequencyNormalisation

def indices (counts : List Int) : Finset Int := (irange 1 counts.length).toFinset

def support (counts : List Int) : Finset Int := (indices counts).filter (fun i => 0 < counts⟦i⟧)

abbrev PositiveRow (counts : List Int) := ↥(support counts)

def countAt (counts : List Int) (i : PositiveRow counts) := counts⟦i.val⟧

theorem range_nodup (a b : Int) : (irange a b).Nodup := by
  apply List.Nodup.map _ List.nodup_range
  intro i j h
  lia

@[simp] theorem mem_indices {xs : List Int} {i : Int} :
    i ∈ indices xs ↔ 1 ≤ i ∧ i ≤ xs.length := by simp [indices]

@[simp] theorem mem_support {xs : List Int} {i : Int} :
    i ∈ support xs ↔ (1 ≤ i ∧ i ≤ xs.length) ∧ 0 < xs⟦i⟧ := by simp [support]

theorem row_mem {xs : List Int} {i : Int} (hi : i ∈ indices xs) : xs⟦i⟧ ∈ xs :=
  Vjl.idx_mem (mem_indices.mp hi).1 (mem_indices.mp hi).2

theorem row_zero {xs : List Int} (nn : ∀ c ∈ xs, 0 ≤ c) {i : Int} (hi : i ∈ indices xs)
    (inactive : ¬0 < xs⟦i⟧) : xs⟦i⟧ = 0 := le_antisymm (le_of_not_gt inactive) (nn _ (row_mem hi))

theorem Prepared.at_index {xs : List Int} {T r M i : Int} (h : Prepared xs T r M) (hi : i ∈ indices xs) :
    RowBounds xs⟦i⟧ T r M := h.rows _ (row_mem hi)

theorem countAt_positive {xs : List Int} (i : PositiveRow xs) : 0 < countAt xs i :=
  (mem_support.mp i.property).2

@[to_additive]
theorem prod_support {α : Type*} [CommMonoid α] (xs : List Int) (f : Int → α)
    (off : ∀ i ∈ indices xs, ¬0 < xs⟦i⟧ → f i = 1) :
    ∏ i : PositiveRow xs, f i.val = ((irange 1 xs.length).map f).prod := by
  calc
    ∏ i : PositiveRow xs, f i.val = ∏ i ∈ support xs, f i := Finset.prod_attach ..
    _ = ∏ i ∈ indices xs, f i := by
      apply prod_subset (filter_subset _ _)
      intro i hi no
      exact off i hi (fun pos => no (mem_filter.mpr ⟨hi,pos⟩))
    _ = _ := List.prod_toFinset f (range_nodup ..)

theorem support_card (xs : List Int) : (Fintype.card (PositiveRow xs) : Int) = activeRows xs := by
  let indicator (i : Int) : Int := if 0 < xs⟦i⟧ then 1 else 0
  have h := sum_support xs indicator (fun i _ h => by simp [indicator, h])
  have one (i : PositiveRow xs) : indicator i.val = 1 := ite_eq_left (countAt_positive i)
  simp_rw [one] at h
  simp only [sum_const, nsmul_eq_mul, mul_one, card_univ] at h
  rw [← activeRows_spec]
  exact h

theorem counts_sum {xs : List Int} (nn : ∀ c ∈ xs, 0 ≤ c) :
    ∑ i, countAt xs i = xs.sum := by
  unfold countAt
  rw [sum_support xs _ (fun i hi no => row_zero nn hi no)]
  simpa using congrArg List.sum (map_eachindex xs id)

theorem support_nonempty {xs : List Int} (pos : 0 < activeRows xs) : Nonempty (PositiveRow xs) := by
  have card := support_card xs
  exact Fintype.card_pos_iff.mp (by lia)

abbrev bottom (xs : List Int) (T r M i : Int) := lowerBound xs⟦i⟧ T r M
abbrev top (xs : List Int) (T r M i : Int) := upperBound xs⟦i⟧ T r M

def pool (xs : List Int) (T r M : Int) := (allTickets xs T r M).toFinset

theorem upper_entry {xs : List Int} {T r M i : Int} (hi : i ∈ indices xs) :
    (upperBounds xs T r M)⟦i⟧ = top xs T r M i := idx_map _ (mem_indices.mp hi).1 (mem_indices.mp hi).2

theorem ticket_membership {xs : List Int} {T r M : Int} {t : Ticket} :
    t ∈ allTickets xs T r M ↔
      Ticket.row t ∈ indices xs ∧ bottom xs T r M (Ticket.row t) < Ticket.level t ∧
      Ticket.level t ≤ top xs T r M (Ticket.row t) ∧
      t = makeTicket (Ticket.row t) (Ticket.level t) xs⟦Ticket.row t⟧ := by
  simp only [allTickets, ticketsFor, rowTickets, List.mem_flatMap, List.mem_map, mem_irange, mem_indices]
  constructor
  · rintro ⟨i, hi, j, ⟨lo, hu⟩, rfl⟩
    exact ⟨hi, by change lowerBound xs⟦i⟧ T r M < j; lia, hu, rfl⟩
  · rintro ⟨hi, lo, hu, ht⟩
    exact ⟨_, hi, _, ⟨by lia, hu⟩, ht.symm⟩

theorem ticket_level_injective (i c : Int) : Function.Injective (fun j => makeTicket i j c) :=
  fun _ _ h => congrArg Ticket.level h

theorem tickets_nodup (xs : List Int) (T r M : Int) : (allTickets xs T r M).Nodup := by
  apply List.nodup_flatMap.mpr
  constructor
  · intro i _
    exact (range_nodup ..).map (ticket_level_injective ..)
  · apply (range_nodup 1 xs.length).imp
    intro a b ne t ha hb
    obtain ⟨u, _, hu⟩ := List.mem_map.mp ha
    obtain ⟨v, _, hv⟩ := List.mem_map.mp hb
    exact ne (congrArg Ticket.row (hu.trans hv.symm))

theorem pool_keys {xs : List Int} {T r M : Int} {a b : Ticket}
    (ha : a ∈ allTickets xs T r M) (hb : b ∈ allTickets xs T r M)
    (eq : Ticket.key a = Ticket.key b) : a = b := by
  have hr : Ticket.row a = Ticket.row b :=
    congrArg (fun k : ℚ ×ₗ (Int ×ₗ Int) => (ofLex (ofLex k).2).1) eq
  have hj : Ticket.level a = Ticket.level b :=
    congrArg (fun k : ℚ ×ₗ (Int ×ₗ Int) => (ofLex (ofLex k).2).2) eq
  calc
    a = makeTicket (Ticket.row a) (Ticket.level a) xs⟦Ticket.row a⟧ := (ticket_membership.mp ha).2.2.2
    _ = makeTicket (Ticket.row b) (Ticket.level b) xs⟦Ticket.row b⟧ := by rw [hr, hj]
    _ = b := (ticket_membership.mp hb).2.2.2.symm

theorem sum_pool {α : Type*} [AddCommMonoid α] (xs : List Int) (T r M : Int) (f : Ticket → α) :
    ∑ t ∈ pool xs T r M, f t =
      ∑ i ∈ indices xs, ∑ j ∈ Ioc (bottom xs T r M i) (top xs T r M i), f (makeTicket i j xs⟦i⟧) := by
  rw [pool, List.sum_toFinset f (tickets_nodup ..), indices, List.sum_toFinset _ (range_nodup ..)]
  unfold allTickets ticketsFor
  simp only [List.flatMap_def, List.map_flatten, List.sum_flatten, List.map_map]
  congr 1
  apply List.map_congr_left
  intro i _
  let l := bottom xs T r M i
  let u := top xs T r M i
  have interval : (irange (l+1) u).toFinset = Ioc l u := by
    ext j
    simp only [List.mem_toFinset, mem_irange, mem_Ioc]
    lia
  rw [← interval, List.sum_toFinset _ (range_nodup ..)]
  simp [rowTickets, List.map_map, l, u, Function.comp_def]

theorem width_count (xs : List Int) (T r M : Int)
    (ordered : ∀ c ∈ xs, lowerBound c T r M ≤ upperBound c T r M)
    (nn : ∀ c ∈ xs, 0 ≤ c) :
    ((allTickets xs T r M).length : Int) = ∑ i : PositiveRow xs,
      (upperBound (countAt xs i) T r M - lowerBound (countAt xs i) T r M) := by
  have s := sum_pool xs T r M (fun _ => (1 : Int))
  simp only [sum_const, nsmul_eq_mul, mul_one, Int.card_Ioc] at s
  change (((allTickets xs T r M).toFinset.card : Nat) : Int) = _ at s
  rw [List.toFinset_card_of_nodup (tickets_nodup ..)] at s
  change _ = ∑ i : PositiveRow xs, (top xs T r M i.val - bottom xs T r M i.val)
  rw [s, sum_support xs (fun i => top xs T r M i - bottom xs T r M i) (by
    intro i hi off
    simp [bottom, top, upperBound, lowerBound, row_zero nn hi off])]
  rw [indices, List.sum_toFinset _ (range_nodup ..)]
  congr 1
  apply List.map_congr_left
  intro i hi
  have bound := ordered _ (Vjl.idx_mem (mem_irange.mp hi).1 (mem_irange.mp hi).2)
  exact Int.toNat_of_nonneg (by lia)

theorem upper_mass (xs : List Int) (T r M : Int) (nn : ∀ c ∈ xs, 0 ≤ c) :
    (upperBounds xs T r M).sum = ∑ i : PositiveRow xs, upperBound (countAt xs i) T r M := by
  change _ = ∑ i : PositiveRow xs, top xs T r M i.val
  rw [sum_support xs (top xs T r M) (by
    intro i hi off
    simp [top, upperBound, row_zero nn hi off])]
  rw [show (irange 1 xs.length).map (top xs T r M) = upperBounds xs T r M from
    map_eachindex xs (fun c => upperBound c T r M)]

def chosen (xs : List Int) (T r M : Int) (p : Ticket) :=
  (pool xs T r M).filter (fun t => Ticket.key t ≤ Ticket.key p)

theorem filtered_count {xs : List Int} {T r M : Int} (test : Ticket → Prop) [DecidablePred test] :
    ((pool xs T r M).filter test).card = ((allTickets xs T r M).filter (fun t => decide (test t))).length := by
  simpa only [pool, List.toFinset_filter, decide_eq_true_eq] using
    List.toFinset_card_of_nodup ((tickets_nodup xs T r M).filter (fun t => decide (test t)))

theorem selected_count {xs : List Int} {T r M rank : Int} {p : Ticket}
    (h : Ticket.Ranked (allTickets xs T r M) rank p) : ((chosen xs T r M p).card : Int) = rank := by
  let ts := allTickets xs T r M
  let low := (pool xs T r M).filter (fun t => Ticket.key t < Ticket.key p)
  have cut : chosen xs T r M p = insert p low := by
    ext t
    simp only [chosen, low, pool, mem_filter, List.mem_toFinset, mem_insert]
    constructor
    · rintro ⟨mem, le⟩
      exact le.lt_or_eq.elim (fun lt => Or.inr ⟨mem, lt⟩) (fun eq => Or.inl (pool_keys mem h.member eq))
    · rintro (rfl | ⟨mem, lt⟩)
      exacts [⟨h.member, le_rfl⟩, ⟨mem, lt.le⟩]
  have low_size : low.card = (Ticket.below ts p).length := filtered_count (fun t => Ticket.key t < Ticket.key p)
  have high_size : (chosen xs T r M p).card = (Ticket.through ts p).length :=
    filtered_count (fun t => Ticket.key t ≤ Ticket.key p)
  have before := h.below_lt
  have within := h.rank_le
  rw [cut, card_insert_of_notMem (by simp [low])] at high_size ⊢
  change ((Ticket.below ts p).length : Int) < rank at before
  change rank ≤ ((Ticket.through ts p).length : Int) at within
  lia

end FrequencyNormalisation
