/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Combinat.search
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic
open Combinat.search.Specs renaming below → below
open Combinat.search.Specs.below renaming ok → belowDefined

namespace Combinat.search

theorem below_zero (v : List Int) (bound : Int) : below v bound 0 = 0 := by
  simp [below, irange]

theorem below_defined (v : List Int) (bound n : Int) (h : n ≤ (v.length : Int)) :
    belowDefined v bound n := fun k hk => by
  have := mem_irange.mp hk
  lia

theorem below_step (v : List Int) (bound i c : Int) (h₁ : 1 ≤ i) (h₂ : i ≤ (v.length : Int))
    (hc : c = below v bound (i - 1)) : below v bound i = c + if v⟦i⟧ < bound then 1 else 0 := by
  obtain ⟨j, rfl⟩ : ∃ j, i = j + 1 := ⟨i - 1, by lia⟩
  simp only [below, irange_snoc (by lia : 1 ≤ j + 1), List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Int.add_zero] at hc ⊢
  rw [hc, show j + 1 - 1 = j by lia]
  simp only [h₁, h₂, true_and]

vjl_program

theorem verified : Claims := by
  vjl_verify [below_zero]
  case «count_below.entry.post(0).1» | «count_below.loop1.post.add(c).1» | «count_below.loop1.post(c).1» =>
    exact below_defined v bound _ (Int.le_refl _)
  case «count_below.entry.post(0).2» =>
    simp only [Obl]
    rw [show (v.length : Int) = 0 by lia, below_zero]
  case «count_below.loop1.post.add(c).2» =>
    simp only [Obl]
    rw [show (v.length : Int) = i by lia, below_step v bound i c (by lia) (by lia) ‹c = _›, ite_eq_left ‹_›]
  case «count_below.loop1.post(c).2» =>
    simp only [Obl]
    rw [show (v.length : Int) = i by lia, below_step v bound i c (by lia) (by lia) ‹c = _›, ite_eq_right ‹_›]
    lia
  case «count_below.loop1.inv.loop1.7» =>
    simp only [Obl]
    rw [show i_state + 1 - 1 = i by lia, below_step v bound i c (by lia) (by lia) ‹c = _›, ite_eq_left ‹_›]
  case «count_below.loop1.inv.loop1.2.7» =>
    simp only [Obl]
    rw [show i_state + 1 - 1 = i by lia, below_step v bound i c (by lia) (by lia) ‹c = _›, ite_eq_right ‹_›]
    lia

end Combinat.search
