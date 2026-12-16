/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import FrequencyNormalisation.Support
import FrequencyNormalisation.Contract

open Vjl Vjl.Logic Finset

namespace FrequencyNormalisation

theorem index_of_mem {xs : List Int} {c : Int} (hc : c ∈ xs) :
    ∃ i ∈ indices xs, xs⟦i⟧ = c := by
  obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hc
  exact ⟨j+1, mem_indices.mpr ⟨by lia, by lia⟩, by simpa [idx, hj] using eq⟩

theorem positive_total {xs : List Int} [Nonempty (PositiveRow xs)] (nn : ∀ c ∈ xs, 0 ≤ c) :
    0 < xs.sum := by
  rw [← counts_sum nn]
  exact sum_pos (fun i _ => countAt_positive i) univ_nonempty

theorem canonical_optimum {xs : List Int} [Nonempty (PositiveRow xs)] {M : Int}
    (nn : ∀ c ∈ xs, 0 ≤ c) (enough : activeRows xs ≤ M) :
    ∃ m, Window.Feasible M m ∧ (∀ v, Window.Feasible M v → Window.score (countAt xs) v ≤ Window.score (countAt xs) m) ∧
      ∀ i : PositiveRow xs, lowerBound (countAt xs i) xs.sum (activeRows xs) M ≤ m i ∧
        m i ≤ upperBound (countAt xs i) xs.sum (activeRows xs) M := by
  obtain ⟨m, hm, best⟩ := Window.exists_optimal (countAt xs) M (by rw [support_card]; exact enough)
  refine ⟨m, hm, best, fun i => ?_⟩
  have bounds := Window.mem_of_optimal (countAt_positive (xs := xs)) hm best i
  rw [counts_sum nn, support_card] at bounds
  simpa only [lowerBound, upperBound, ite_eq_right (countAt_positive i).ne'] using bounds

theorem prepare {xs : List Int} {M : Int} (nn : ∀ c ∈ xs, 0 ≤ c) (pos : 0 < activeRows xs)
    (enough : activeRows xs ≤ M) (capacity : 4 * (activeRows xs - 1) ≤ ticketCapacity) :
    Prepared xs xs.sum (activeRows xs) M := by
  classical
  have := support_nonempty pos
  obtain ⟨m, hm, _, box⟩ := canonical_optimum nn enough
  have ordered (c) (hc : c ∈ xs) : lowerBound c xs.sum (activeRows xs) M ≤ upperBound c xs.sum (activeRows xs) M := by
    by_cases zero : c = 0
    · simp [lowerBound, upperBound, zero]
    obtain ⟨i, hi, eq⟩ := index_of_mem hc
    have positive : 0 < c := by have := nn c hc; lia
    let a : PositiveRow xs := ⟨i, mem_filter.mpr ⟨hi, eq ▸ positive⟩⟩
    have point := (box a).1.trans (box a).2
    simpa [a, countAt, eq] using point
  have width := Window.width (countAt xs) (countAt_positive (xs := xs)) M
  rw [counts_sum nn, support_card] at width
  have span := width_count xs xs.sum (activeRows xs) M ordered nn
  have high := sum_le_sum (s := (univ : Finset (PositiveRow xs))) (fun i _ => (box i).2)
  have low := sum_le_sum (s := (univ : Finset (PositiveRow xs))) (fun i _ => (box i).1)
  rw [hm.2, ← upper_mass _ _ _ _ nn] at high
  rw [hm.2] at low
  have width_rows : (∑ i : PositiveRow xs, (upperBound (countAt xs i) xs.sum (activeRows xs) M -
      lowerBound (countAt xs i) xs.sum (activeRows xs) M)) ≤ 4 * activeRows xs - 4 := by
    simpa only [lowerBound, upperBound, ite_eq_right (countAt_positive _).ne'] using width
  rw [← width_count _ _ _ _ ordered nn] at width_rows
  rw [sum_sub_distrib, ← upper_mass _ _ _ _ nn] at span
  refine ⟨?_, ?_, by lia, by lia⟩
  · intro c hc
    refine ⟨nn c hc, positive_total nn, ordered c hc, ?_⟩
    unfold upperBound Window.upper
    split <;> lia
  · lia

theorem selected_in_row {xs : List Int} {T r M i : Int} (hi : i ∈ indices xs) (p : Ticket) :
    spent (allTickets xs T r M) p i =
      ((Ioc (bottom xs T r M i) (top xs T r M i)).filter
        (fun j => Ticket.key (makeTicket i j xs⟦i⟧) ≤ Ticket.key p)).card := by
  let cheap := fun t => Ticket.key t ≤ Ticket.key p
  let indicator (t : Ticket) : Nat := if Ticket.row t = i then if cheap t then 1 else 0 else 0
  have count := sum_pool xs T r M indicator
  have row (x : Int) :
      ∑ j ∈ Ioc (bottom xs T r M x) (top xs T r M x), indicator (makeTicket x j xs⟦x⟧) =
        if x = i then ((Ioc (bottom xs T r M i) (top xs T r M i)).filter
          (fun j => cheap (makeTicket i j xs⟦i⟧))).card else 0 := by
    set_option backward.isDefEq.respectTransparency.types false in
    by_cases same : x = i <;> simp [indicator, makeTicket, Ticket.row, same, sum_boole]
  simp_rw [row] at count
  rw [sum_ite_eq', ite_eq_left hi] at count
  simp only [spent, Ticket.through, List.filter_filter, ← Bool.decide_and, ← filtered_count]
  rw [Finset.card_filter]
  simpa only [indicator, cheap, Bool.and_eq_true, decide_eq_true_eq, ite_and] using count

theorem ticket_parameters {xs : List Int} {T r M : Int} (h : Prepared xs T r M) {t : Ticket}
    (ht : t ∈ allTickets xs T r M) : 0 < xs⟦Ticket.row t⟧ ∧ 1 < Ticket.level t := by
  obtain ⟨hi, lo, hu, _⟩ := ticket_membership.mp ht
  have rb := h.at_index hi
  by_cases zero : xs⟦Ticket.row t⟧ = 0
  · simp [bottom, top, lowerBound, upperBound, zero] at lo hu
    lia
  · have pos : 0 < xs⟦Ticket.row t⟧ := by have := rb.nonnegative; lia
    exact ⟨pos, (lower_positive pos).trans_lt lo⟩

theorem ticket_powers {xs : List Int} {T r M : Int} (h : Prepared xs T r M) {t : Ticket}
    (ht : t ∈ allTickets xs T r M) : 0 < Ticket.numerator t ∧ Ticket.valid t := by
  have high := (ticket_parameters h ht).2
  obtain ⟨_, _, _, eq⟩ := ticket_membership.mp ht
  change 0 < Ticket.numerator t ∧ 0 < Ticket.denominator t
  constructor <;> (conv => rhs; rw [eq]) <;> exact pow_pos (by lia) _

theorem emitted_inputs {xs : List Int} {T r M : Int} (h : Prepared xs T r M) :
    TicketInput (allTickets xs T r M) := ⟨h.total_width, fun _ ht => (ticket_powers h ht).2⟩

theorem emitted_rows {xs : List Int} {T r M : Int} (h : Prepared xs T r M) :
    TicketRows (upperBounds xs T r M) (allTickets xs T r M) := by
  constructor
  · intro a ha
    obtain ⟨c, hc, rfl⟩ := List.mem_map.mp ha
    exact (lower_nonnegative ..).trans (h.rows c hc).ordered
  · intro t ht
    simpa [upperBounds] using mem_indices.mp (ticket_membership.mp ht).1

noncomputable def ticketLoss (t : Ticket) : ℝ :=
  Real.log (Ticket.numerator t) - Real.log (Ticket.denominator t)

theorem ticketLoss_make (row j : Int) {c : Int} (hc : 0 ≤ c) :
    ticketLoss (makeTicket row j c) = (c : ℝ) * Real.log j - (c : ℝ) * Real.log ((j-1 : Int) : ℝ) := by
  have cast : (c.toNat : ℝ) = c := by exact_mod_cast Int.toNat_of_nonneg hc
  simp only [ticketLoss, makeTicket, Ticket.numerator, Ticket.denominator, Int.cast_pow, Real.log_pow, cast]

theorem ticketLoss_mono {a b : Ticket} (ad : Ticket.valid a) (bd : Ticket.valid b)
    (an : 0 < Ticket.numerator a) (bn : 0 < Ticket.numerator b) (le : Ticket.key a ≤ Ticket.key b) :
    ticketLoss a ≤ ticketLoss b := by
  have positive (x : Int) (h : 0 < x) : (0 : ℝ) < x := by exact_mod_cast h
  have ratio : (Ticket.numerator a : ℚ) / Ticket.denominator a ≤
      (Ticket.numerator b : ℚ) / Ticket.denominator b := by
    rcases Prod.Lex.toLex_le_toLex.mp le with smaller | ⟨eq, _⟩
    · exact smaller.le
    · exact eq.le
  unfold ticketLoss
  rw [← Real.log_div (positive _ an).ne' (positive _ ad).ne', ← Real.log_div (positive _ bn).ne' (positive _ bd).ne']
  apply Real.log_le_log (div_pos (positive _ an) (positive _ ad))
  exact_mod_cast ratio

theorem ticket_row_decreasing {i j k c : Int} (hc : 0 < c) (hj : 1 < j) (hjk : j < k) :
    Ticket.key (makeTicket i k c) < Ticket.key (makeTicket i j c) := by
  have valid (x : Int) (hx : 1 < x) : Ticket.valid (makeTicket i x c) := pow_pos (by lia : 0 < x-1) _
  apply (Ticket.key_lt_iff (valid k (by lia)) (valid j hj)).mpr
  left
  change k ^ c.toNat * (j-1) ^ c.toNat < j ^ c.toNat * (k-1) ^ c.toNat
  rw [← mul_pow, ← mul_pow]
  exact pow_lt_pow_left₀ (by nlinarith only [hjk]) (mul_nonneg (by lia) (by lia)) (by lia)

theorem suffix_threshold {L U j : Int} (p : Int → Prop) [DecidablePred p]
    (closed : ∀ a ∈ Ioc L U, ∀ b ∈ Ioc L U, a < b → p a → p b) (hj : j ∈ Ioc L U) :
    p j ↔ U - (((Ioc L U).filter p).card : Int) < j := by
  have bounds := mem_Ioc.mp hj
  constructor
  · intro yes
    have subset : Icc j U ⊆ (Ioc L U).filter p := by
      intro k hk
      obtain ⟨lo, hi⟩ := mem_Icc.mp hk
      have inside := mem_Ioc.mpr ⟨bounds.1.trans_le lo, hi⟩
      exact mem_filter.mpr ⟨inside, lo.eq_or_lt.elim (fun eq => eq ▸ yes) (fun lt => closed j hj k inside lt yes)⟩
    have size : ((Icc j U).card : Int) ≤ ((Ioc L U).filter p).card := by exact_mod_cast card_le_card subset
    rw [Int.card_Icc_of_le j U (by lia)] at size
    lia
  · intro large
    by_contra no
    have subset : (Ioc L U).filter p ⊆ Ioc j U := by
      intro k hk
      obtain ⟨inside, good⟩ := mem_filter.mp hk
      refine mem_Ioc.mpr ⟨?_, (mem_Ioc.mp inside).2⟩
      rcases lt_trichotomy k j with lt | eq | gt
      · exact False.elim (no (closed k inside j hj lt good))
      · exact False.elim (no (eq ▸ good))
      · exact gt
    have size : (((Ioc L U).filter p).card : Int) ≤ (Ioc j U).card := by exact_mod_cast card_le_card subset
    rw [Int.card_Ioc_of_le j U bounds.2] at size
    lia

def removed (xs : List Int) (T r M : Int) (f : Int → Int) : Finset Ticket :=
  (pool xs T r M).filter (fun t => f (Ticket.row t) < Ticket.level t)

def InBox (xs : List Int) (T r M : Int) (f : Int → Int) : Prop :=
  ∀ i ∈ indices xs, bottom xs T r M i ≤ f i ∧ f i ≤ top xs T r M i

noncomputable def scoreAll (xs : List Int) (f : Int → Int) : ℝ :=
  ∑ i ∈ indices xs, ((xs⟦i⟧ : Int) : ℝ) * Real.log (f i)

theorem score_active (xs : List Int) (f : Int → Int) (nn : ∀ c ∈ xs, 0 ≤ c) :
    Window.score (countAt xs) (fun i => f i.val) = scoreAll xs f := by
  change (∑ i : PositiveRow xs, (((xs⟦i.val⟧ : Int) : ℝ) * Real.log (f i.val))) = _
  rw [sum_support xs (fun i => ((xs⟦i⟧ : Int) : ℝ) * Real.log (f i)) (by
    intro i hi off
    simp [row_zero nn hi off])]
  exact (List.sum_toFinset _ (range_nodup ..)).symm

private theorem interval_above {L m U : Int} (lm : L ≤ m) :
    (Ioc L U).filter (fun j => m < j) = Ioc m U := by
  ext j
  simp only [mem_filter, mem_Ioc]
  lia

theorem telescoping {α : Type*} [AddCommGroup α] (g : Int → α) {m U : Int} (hu : m ≤ U) :
    ∑ j ∈ Ioc m U, (g j - g (j-1)) = g U - g m := by
  rw [Int.Ioc_eq_finset_map, sum_map]
  calc
    _ = ∑ k ∈ range (U-m).toNat, (g (m + ((k+1 : Nat) : Int)) - g (m+k)) := by
      apply sum_congr rfl
      intro k _
      change g (m+1+k) - g (m+1+k-1) = _
      congr 2 <;> lia
    _ = _ := by simpa [Int.toNat_of_nonneg (by lia : 0 ≤ U-m)] using
        sum_range_sub (fun k : Nat => g (m+k)) (U-m).toNat

theorem removed_sum {α : Type*} [AddCommGroup α] {xs : List Int} {T r M : Int} {f : Int → Int}
    (box : InBox xs T r M f) (cost : Ticket → α) (g : Int → Int → α)
    (step : ∀ i ∈ indices xs, ∀ j ∈ Ioc (bottom xs T r M i) (top xs T r M i),
      cost (makeTicket i j xs⟦i⟧) = g i j - g i (j-1)) :
    ∑ t ∈ removed xs T r M f, cost t = ∑ i ∈ indices xs, (g i (top xs T r M i) - g i (f i)) := by
  rw [removed, sum_filter, sum_pool]
  refine sum_congr rfl fun i hi => ?_
  change (∑ j ∈ Ioc _ _, if f i < j then cost (makeTicket i j xs⟦i⟧) else 0) = _
  rw [← sum_filter]
  have inside := box i hi
  calc
    _ = ∑ j ∈ (Ioc (bottom xs T r M i) (top xs T r M i)).filter (fun j => f i < j),
        (g i j - g i (j-1)) :=
      sum_congr rfl fun j hj => step i hi j (mem_filter.mp hj).1
    _ = _ := by rw [interval_above inside.1, telescoping _ inside.2]

theorem removed_card {xs : List Int} {T r M : Int} {f : Int → Int} (box : InBox xs T r M f) :
    ((removed xs T r M f).card : Int) = (upperBounds xs T r M).sum - mass xs.length f := by
  have h := removed_sum box (fun _ => (1 : Int)) (fun _ j => j) (by intros; lia)
  simp only [sum_const, nsmul_eq_mul, mul_one, sum_sub_distrib] at h
  rw [indices, List.sum_toFinset _ (range_nodup ..), List.sum_toFinset _ (range_nodup ..)] at h
  rw [show (irange 1 xs.length).map (top xs T r M) = upperBounds xs T r M from
    map_eachindex xs (fun c => upperBound c T r M)] at h
  exact h

theorem removed_loss {xs : List Int} {T r M : Int} {f : Int → Int}
    (nn : ∀ c ∈ xs, 0 ≤ c) (box : InBox xs T r M f) :
    ∑ t ∈ removed xs T r M f, ticketLoss t = scoreAll xs (top xs T r M) - scoreAll xs f := by
  have h := removed_sum box ticketLoss (fun i j => ((xs⟦i⟧ : Int) : ℝ) * Real.log j) (by
    intro i hi j _
    exact ticketLoss_make _ _ (nn _ (row_mem hi)))
  exact h.trans (sum_sub_distrib ..)

private def extendRows (xs : List Int) (m : PositiveRow xs → Int) (i : Int) : Int :=
  if h : i ∈ support xs then m ⟨i,h⟩ else 0

private theorem supported_mass {xs : List Int} {M : Int} {f : Int → Int}
    (nn : ∀ c ∈ xs, 0 ≤ c) (ok : Eligible xs xs.length M f) : Window.Feasible M (fun i : PositiveRow xs => f i.val) := by
  constructor
  · intro i
    obtain ⟨bounds, pos⟩ := mem_support.mp i.property
    have p := ok.support i.val (mem_irange.mpr bounds)
    simpa [permitted, pos.ne', Int.lt_iff_add_one_le] using p
  · rw [sum_support xs f (by
      intro i hi off
      simpa [permitted, row_zero nn hi off] using ok.support i (mem_irange.mpr (mem_indices.mp hi)))]
    exact ok.sum

private theorem extension_mass {xs : List Int} {M : Int} {m : PositiveRow xs → Int}
    (hm : Window.Feasible M m) : mass xs.length (extendRows xs m) = M := by
  have expand := sum_support xs (extendRows xs m) (by
    intro i hi off
    exact dite_eq_right (fun yes => off (mem_support.mp yes).2))
  have same (i : PositiveRow xs) : extendRows xs m i.val = m i := dite_eq_left i.property
  simp_rw [same] at expand
  exact expand.symm.trans hm.2

private theorem box_eligible {xs : List Int} {T r M : Int} {f : Int → Int} (prepared : Prepared xs T r M)
    (box : InBox xs T r M f) (total : mass xs.length f = M) : Eligible xs xs.length M f := by
  refine ⟨fun i hi => ?_, total⟩
  have ix := mem_indices.mpr (mem_irange.mp hi)
  have limits := box i ix
  have row := prepared.at_index ix
  by_cases z : xs⟦i⟧ = 0
  · simp [permitted, bottom, top, lowerBound, upperBound, z] at limits ⊢
    lia
  · have positive : 0 < xs⟦i⟧ := by have := row.nonnegative; lia
    exact (ite_eq_right z).mpr ((lower_positive positive).trans limits.1)

private theorem product_on_support {xs : List Int} (f : Int → Int) (nn : ∀ c ∈ xs, 0 ≤ c) :
    product xs xs.length f = Window.likelihoodProduct (countAt xs) (fun i => f i.val) := by
  symm
  apply prod_support xs (fun i => f i ^ xs⟦i⟧.toNat)
  intro i hi off
  simp [row_zero nn hi off]

private theorem global_of_window {xs ys : List Int} {M : Int} (nn : ∀ c ∈ xs, 0 ≤ c)
    (pos : 0 < activeRows xs) (enough : activeRows xs ≤ M) (len : ys.length = xs.length)
    (prepared : Prepared xs xs.sum (activeRows xs) M)
    (box : InBox xs xs.sum (activeRows xs) M (fun i => ys⟦i⟧)) (total : mass xs.length (fun i => ys⟦i⟧) = M)
    (bestBox : ∀ f : Int → Int, InBox xs xs.sum (activeRows xs) M f → mass xs.length f = M →
      scoreAll xs f ≤ scoreAll xs (fun i => ys⟦i⟧)) : frequency_normalisation.ensures xs M ys := by
  have := support_nonempty pos
  have yes := box_eligible prepared box total
  apply ensures_of_optimal nn pos enough len yes
  intro f feasible
  obtain ⟨m, hm, maximal, inside⟩ := canonical_optimum nn enough
  have full : InBox xs xs.sum (activeRows xs) M (extendRows xs m) := by
    intro i hi
    by_cases active : i ∈ support xs
    · simpa only [extendRows, dite_eq_left active, countAt] using inside ⟨i,active⟩
    · have off : ¬0 < xs⟦i⟧ := fun yes => active (mem_filter.mpr ⟨hi,yes⟩)
      simp [extendRows, active, top, bottom, lowerBound, upperBound, row_zero nn hi off]
  have largest := bestBox _ full (extension_mass hm)
  rw [← score_active _ _ nn, ← score_active _ _ nn] at largest
  have same : (fun i : PositiveRow xs => extendRows xs m i.val) = m := funext (fun i => dite_eq_left i.property)
  rw [same] at largest
  rw [product_on_support f nn, product_on_support _ nn]
  exact (Window.likelihood_le_iff (fun i => (countAt_positive i).le)
    (supported_mass nn feasible).1 (supported_mass nn yes).1).mpr
    ((maximal _ (supported_mass nn feasible)).trans largest)

theorem upper_optimal {xs : List Int} {M : Int} (nn : ∀ c ∈ xs, 0 ≤ c) (pos : 0 < activeRows xs)
    (enough : activeRows xs ≤ M) (prepared : Prepared xs xs.sum (activeRows xs) M)
    (total : (upperBounds xs xs.sum (activeRows xs) M).sum - M = 0) :
    frequency_normalisation.ensures xs M (upperBounds xs xs.sum (activeRows xs) M) := by
  let ys := upperBounds xs xs.sum (activeRows xs) M
  have box : InBox xs xs.sum (activeRows xs) M (fun i => ys⟦i⟧) := by
    intro i hi
    change bottom xs xs.sum (activeRows xs) M i ≤ ys⟦i⟧ ∧ ys⟦i⟧ ≤ top xs xs.sum (activeRows xs) M i
    rw [show ys⟦i⟧ = _ from upper_entry hi]
    exact ⟨(prepared.at_index hi).ordered, le_rfl⟩
  have len : ys.length = xs.length := by simp [ys, upperBounds]
  have mass_ys : mass xs.length (fun i => ys⟦i⟧) = M := by
    rw [← len, mass_entries]
    dsimp [ys]
    lia
  apply global_of_window nn pos enough len prepared box mass_ys
  intro f other fsum
  have point : ∀ i ∈ indices xs, f i ≤ ys⟦i⟧ := fun i hi => (upper_entry hi).symm ▸ (other i hi).2
  have equal := (sum_eq_sum_iff_of_le point).mp (by
    rw [indices, List.sum_toFinset _ (range_nodup ..), List.sum_toFinset _ (range_nodup ..)]
    exact fsum.trans mass_ys.symm)
  exact (sum_congr rfl fun i hi => by rw [equal i hi]).le

private theorem allocation_entry {xs : List Int} {T r M : Int} (prepared : Prepared xs T r M)
    (p : Ticket) {i : Int} (hi : i ∈ indices xs) :
    (allocated (upperBounds xs T r M) (allTickets xs T r M) p)⟦i⟧ =
      top xs T r M i - spent (allTickets xs T r M) p i := by
  obtain ⟨lo, upper⟩ := mem_indices.mp hi
  rw [allocated_at _ _ _ _ lo (by simpa [upperBounds] using upper) (emitted_rows prepared).indices]
  rw [upper_entry hi]

theorem selected_optimal {xs : List Int} {M : Int} (nn : ∀ c ∈ xs, 0 ≤ c) (pos : 0 < activeRows xs)
    (enough : activeRows xs ≤ M) (h : Prepared xs xs.sum (activeRows xs) M) (p : Ticket)
    (ranked : Ticket.Ranked (allTickets xs xs.sum (activeRows xs) M) ((upperBounds xs xs.sum (activeRows xs) M).sum - M) p) :
    frequency_normalisation.ensures xs M (allocated (upperBounds xs xs.sum (activeRows xs) M) (allTickets xs xs.sum (activeRows xs) M) p) := by
  classical
  let T := xs.sum
  let r := activeRows xs
  let ts := allTickets xs T r M
  let up := upperBounds xs T r M
  let ys := allocated up ts p
  let result := fun i : Int => ys⟦i⟧
  let selected := chosen xs T r M p
  have box : InBox xs T r M result := by
    intro i hi
    have rb := h.at_index hi
    change bottom xs T r M i ≤ ys⟦i⟧ ∧ ys⟦i⟧ ≤ top xs T r M i
    rw [show ys⟦i⟧ = _ from allocation_entry h p hi, selected_in_row hi]
    have bound := card_filter_le (s := Ioc (bottom xs T r M i) (top xs T r M i))
      (fun j => Ticket.key (makeTicket i j xs⟦i⟧) ≤ Ticket.key p)
    have ordered : bottom xs T r M i ≤ top xs T r M i := rb.ordered
    rw [Int.card_Ioc] at bound
    lia
  have erased : removed xs T r M result = selected := by
    ext t
    simp only [removed, selected, chosen, mem_filter]
    apply and_congr_right
    intro ht
    have mem : t ∈ allTickets xs T r M := List.mem_toFinset.mp ht
    obtain ⟨hi, lo, high, concrete⟩ := ticket_membership.mp mem
    let i := Ticket.row t
    have cp := (ticket_parameters h mem).1
    have lower := lower_positive (T := T) (r := r) (M := M) cp
    let cheap := fun j : Int => Ticket.key (makeTicket i j xs⟦i⟧) ≤ Ticket.key p
    have ordered : ∀ a ∈ Ioc (bottom xs T r M i) (top xs T r M i), ∀ b ∈ Ioc (bottom xs T r M i) (top xs T r M i),
        a < b → cheap a → cheap b := by
      intro a ha b _ ab good
      exact (ticket_row_decreasing cp (lower.trans_lt (mem_Ioc.mp ha).1) ab).le.trans good
    have suffix := suffix_threshold cheap ordered (mem_Ioc.mpr ⟨lo, high⟩)
    change ys⟦i⟧ < Ticket.level t ↔ _
    rw [show ys⟦i⟧ = _ from allocation_entry h p hi, selected_in_row hi]
    exact suffix.symm.trans (by unfold cheap; rw [← concrete])
  have selected_size : (selected.card : Int) = up.sum - M := selected_count ranked
  have size := removed_card box
  rw [erased] at size
  have total : mass xs.length result = M := by change (selected.card : Int) = up.sum - mass xs.length result at size; lia
  have len : ys.length = xs.length := by simp [ys, up, upperBounds]
  apply global_of_window nn pos enough len h box total
  intro f competitor fsum
  have same : selected.card = (removed xs T r M f).card := by
    have other := removed_card competitor
    change ((removed xs T r M f).card : Int) = up.sum - mass xs.length f at other
    lia
  have cheaper := cheapest_sum_le ticketLoss same (by
    intro a ha b hb out
    obtain ⟨in_a, cut⟩ := mem_filter.mp ha
    have in_b := (mem_filter.mp hb).1
    have gt : Ticket.key p < Ticket.key b := lt_of_not_ge (fun cheap => out (mem_filter.mpr ⟨in_b, cheap⟩))
    have ma : a ∈ ts := List.mem_toFinset.mp in_a
    have mb : b ∈ ts := List.mem_toFinset.mp in_b
    obtain ⟨an, ad⟩ := ticket_powers h ma
    obtain ⟨bn, bd⟩ := ticket_powers h mb
    exact ticketLoss_mono ad bd an bn (cut.trans gt.le))
  rw [← erased, removed_loss nn box, removed_loss nn competitor] at cheaper
  linarith

end FrequencyNormalisation
