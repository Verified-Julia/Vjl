/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import FrequencyNormalisation.Program
import FrequencyNormalisation.Optimality

open Vjl Vjl.Logic

namespace FrequencyNormalisation

private theorem input_facts {xs : List Int} {M : Int} (h : frequency_normalisation.requires xs M) :
    1 ≤ M ∧ (∀ c ∈ xs, 0 ≤ c) ∧ 4 * (activeRows xs - 1) ≤ ticketCapacity := by
  change 1 ≤ M ∧ (∀ i ∈ irange 1 xs.length, 0 ≤ xs⟦i⟧) ∧
    4 * (Specs.positive_rows xs - 1) ≤ ticketCapacity at h
  refine ⟨h.1, ?_, by simpa [activeRows_spec] using h.2.2⟩
  intro c hc
  obtain ⟨i, hi, rfl⟩ := index_of_mem hc
  exact h.2.1 i (mem_irange.mpr (mem_indices.mp hi))

private theorem no_solution {xs : List Int} {M : Int} (fail : activeRows xs = 0 ∨ M < activeRows xs) :
    frequency_normalisation.ensures xs M [] := by
  change ((_ ∨ _) → _) ∧ (¬(_ ∨ _) → _)
  rw [activeRows_spec]
  exact ⟨fun _ => rfl, fun no => False.elim (no fail)⟩

theorem frequency_normalisation.proof : frequency_normalisation.Obligations := by
  vjl_auto2 keep
  all_goals obtain ⟨budget_ge, nn, cap⟩ := input_facts pre
  case «frequency_normalisation.entry.pre.frequency_totals» => exact nn
  all_goals subst_vars
  all_goals dsimp only at *
  case «frequency_normalisation.entry.post()» => exact no_solution (Or.inl (by vjl_lia))
  case «frequency_normalisation.entry.post().2» => exact no_solution (Or.inr (by vjl_lia))
  all_goals
    have nonnegative : 0 ≤ activeRows counts := Int.natCast_nonneg _
    have pos : 0 < activeRows counts := by vjl_lia
    have enough : activeRows counts ≤ budget := by vjl_lia
    have prepared := prepare nn pos enough cap
  case «frequency_normalisation.entry.pre.frequency_upper» => exact prepared
  case «frequency_normalisation.entry.pre.frequency_tickets» => exact prepared
  case «frequency_normalisation.entry.pre.frequency_excess» =>
    have low := prepared.excess_nonneg
    have size := prepared.excess_le
    have width := prepared.total_width
    have high : ticketCapacity ≤ IntTy.i64.max := ticketCapacity_growth.2.1.trans (by decide)
    have imin : IntTy.i64.min ≤ 0 := by decide
    constructor <;> lia
  case «frequency_normalisation.entry.post(res)» => exact upper_optimal nn pos enough prepared (by vjl_lia)
  case «frequency_normalisation.entry.pre.frequency_select» =>
    exact ⟨emitted_inputs prepared, by vjl_lia [prepared.excess_nonneg], prepared.excess_le⟩
  case «frequency_normalisation.entry.pre.frequency_decrement» =>
    exact ⟨emitted_inputs prepared, emitted_rows prepared, (emitted_inputs prepared).valid _ frequency_select_post.member⟩
  case «frequency_normalisation.entry.post(res).2» => exact selected_optimal nn pos enough prepared _ frequency_select_post

end FrequencyNormalisation
