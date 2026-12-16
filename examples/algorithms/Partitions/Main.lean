/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Program
import Partitions.MainFacts

open Vjl Vjl.Logic

namespace Partitions

theorem same_ext {x p : List Int} (length : x.length = p.length)
    (agree : ∀ j : Int, 1 ≤ j → j ≤ x.length → x⟦j⟧ = p⟦j⟧) : x = p := by
  apply List.ext_getElem length
  intro m inside inside'
  have equal := agree ((m : Int) + 1) (by lia) (by lia)
  rwa [idx_nat inside, idx_nat inside'] at equal

theorem differs_of {x p : List Int} {res : Bool} (compared : res = decide (x = p)) (no : ¬res = true) : ¬x = p :=
  fun same => no (by rw [compared]; exact decide_eq_true same)

theorem _same__vec_i64__vec_i64.proof : _same__vec_i64__vec_i64.Obligations := by
  vjl_vc
  case «_same__vec_i64__vec_i64.entry.inv.loop1» =>
    have length := ‹(x.length : Int) = p.length›
    exact ⟨by lia, Int.le_refl 0, Int.natCast_nonneg _, fun j low high => by lia⟩
  case «_same__vec_i64__vec_i64.entry.post(false)» =>
    have differ := ‹¬(x.length : Int) = p.length›
    exact (decide_eq_false fun same => differ (by rw [same])).symm
  case «_same__vec_i64__vec_i64.loop1.post(false)» =>
    have differ := ‹¬x⟦i + 1⟧ = p⟦i + 1⟧›
    exact (decide_eq_false fun same => differ (by rw [same])).symm
  case «_same__vec_i64__vec_i64.loop1.post(true)» =>
    have i_hi := inv.i_hi
    exact (decide_eq_true (same_ext inv.length fun j low high => inv.agree j low (by lia))).symm
  all_goals
    have length : (x.length : Int) = p.length := by rw [inv.length]
    have i_lo := inv.i_lo
    have i64_hi := i64_max
    have i64_lo := i64_min
    simp only [IntTy.InRange] at x_len
    first
    | exact ⟨inv.length, by lia, by lia, fun j low high => by
        by_cases last : j = i + 1
        · rw [last]
          assumption
        · exact inv.agree j low (by lia)⟩
    | (apply Measure.lt_of_lt_after [] (left := []) (right := []); lia)
    | (simp only [IntTy.InRange]; lia)
    | (constructor <;> lia)

theorem _in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.entry.proof :
    _in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.entry.Obligations := by
  vjl_vc
  all_goals
    have i64_hi := i64_max
    have i64_lo := i64_min
    simp only [IntTy.InRange] at C_len n_range
  case «_in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.entry.pre._descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!» =>
    refine ⟨?_, pre.descend_input n_range.2⟩
    unfold Obl
    repeat' apply And.intro
    all_goals first | trivial | assumption
  case «_in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.entry.pre._next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!» =>
    refine ⟨?_, pre.retry_input ‹Descended w C x _ lev _ cnt _ 0 x.length n _ _ _ _ _›⟩
    unfold Obl
    repeat' apply And.intro
    all_goals first | trivial | assumption
  case «_in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.entry.inv.loop1» =>
    have moved := ‹Descended w C x _ lev _ cnt _ 0 x.length n _ _ _ _ _›
    have failed := ‹¬_ = true›
    rw [Bool.not_eq_true] at failed
    rw [failed] at moved
    have start := pre.start_retry (p := p) moved ‹Advanced w C _ x' _ lev' _ cnt' _ _ _ _ _ _ _›
    simp only [Bool.decide_eq_true] at start ⊢
    exact start
  case «_in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.entry.inv.loop1.2» =>
    have moved := ‹Descended w C x x' lev lev' cnt cnt' 0 x.length n _ _ _ _ _›
    have succeeded : res.1 = true := by simpa using ‹¬¬res.1 = true›
    rw [succeeded] at moved ⊢
    simp only [decide_true]
    exact pre.start_found moved
  all_goals (simp only [IntTy.InRange]; lia)

theorem _in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.proof :
    _in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.Obligations := by
  vjl_vc
  case «_in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.post(true)» =>
    have same : x = p := by simpa using (‹res = decide (x = p)›.symm.trans ‹res = true›)
    exact (decide_eq_true (inv.hit ‹found = true› same)).symm
  case «_in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.post(false)» =>
    exact (decide_eq_false (inv.miss ‹¬found = true›)).symm
  case «_in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.inv.loop1» =>
    have next := inv.advance ‹found = true› (differs_of (by assumption) (by assumption))
      ‹Advanced w C x x' lev lev' cnt cnt' depth t s _ _ _ _›
    simp only [Bool.decide_eq_true] at next ⊢
    exact next
  case «_in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.measure.loop1» =>
    have smaller := Listing.lighter ‹found = true› ‹Advanced w C x x' lev lev' cnt cnt' depth t s _ _ _ _›
    simp only [Bool.decide_eq_true] at smaller ⊢
    exact smaller
  case «_in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1.pre._next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!» =>
    refine ⟨?_, inv.next_input⟩
    unfold Obl
    repeat' apply And.intro
    all_goals first | trivial | assumption
  all_goals
    have i64_hi := i64_max
    have i64_lo := i64_min
    simp only [IntTy.InRange]
    lia

end Partitions
