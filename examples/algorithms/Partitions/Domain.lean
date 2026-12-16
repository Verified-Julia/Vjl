/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Reference

open Vjl Vjl.Logic

namespace Partitions

theorem in_partitions.Satisfiable.proof : in_partitions.Satisfiable := by
  refine ⟨[in_partitions.self, .ref 0, .int .i64 0, .int .i64 0, .ref 1, .ref 2],
    [(.vec [] (.int .i64)), (.vec [] (.int .i64)), (.vec [] (.int .i64))], ?_⟩
  dsimp only [in_partitions.spec]
  exact ⟨0, ([] : List Int), (0 : Int), (0 : Int), 1, ([] : List Int), 2, ([] : List Int), by vjl_witness⟩

theorem lib_Base_Checked_add_with_overflow__i64__i64.Realizable.proof :
    lib_Base_Checked_add_with_overflow__i64__i64.Realizable := by
  rintro _ heap ⟨x, y, rfl, x_range, y_range, _⟩
  by_cases fits : IntTy.i64.InRange (x + y)
  · exact ⟨_, heap, x, y, (x + y, false), rfl, x_range, y_range, rfl, ⟨fits, trivial⟩, Frame.refl ..,
      by simp [lib_Base_Checked_add_with_overflow__i64__i64.ensures, IntTy.InRange] at fits ⊢; exact fits⟩
  · exact ⟨_, heap, x, y, (0, true), rfl, x_range, y_range, rfl, ⟨(by decide : IntTy.i64.InRange 0), trivial⟩,
      Frame.refl .., by simp [lib_Base_Checked_add_with_overflow__i64__i64.ensures, IntTy.InRange] at fits ⊢; lia⟩

theorem lib_Base_Checked_add_with_overflow__i128__i128.Realizable.proof :
    lib_Base_Checked_add_with_overflow__i128__i128.Realizable := by
  rintro _ heap ⟨x, y, rfl, x_range, y_range, _⟩
  by_cases fits : IntTy.i128.InRange (x + y)
  · exact ⟨_, heap, x, y, (x + y, false), rfl, x_range, y_range, rfl, ⟨fits, trivial⟩, Frame.refl ..,
      by simp [lib_Base_Checked_add_with_overflow__i128__i128.ensures, IntTy.InRange] at fits ⊢; exact fits⟩
  · exact ⟨_, heap, x, y, (0, true), rfl, x_range, y_range, rfl, ⟨(by decide : IntTy.i128.InRange 0), trivial⟩,
      Frame.refl .., by
        simp [lib_Base_Checked_add_with_overflow__i128__i128.ensures, IntTy.InRange] at fits ⊢; lia⟩

theorem boundary_below (v : List Int) (x : Int) (m : Nat) (inside : m ≤ v.length) :
    ∃ r : Int, 0 ≤ r ∧ r ≤ m ∧ (∀ i : Int, 1 ≤ i → i ≤ r → v⟦i⟧ ≤ x) ∧ (r = m ∨ x < v⟦r + 1⟧) := by
  induction m with
  | zero => exact ⟨0, Int.le_refl 0, Int.le_refl 0, fun i low high => by lia, Or.inl rfl⟩
  | succ m ih =>
    obtain ⟨r, r_lo, r_hi, below, edge⟩ := ih (by lia)
    rcases edge with full | above
    · by_cases next : v⟦(m : Int) + 1⟧ ≤ x
      · refine ⟨(m : Int) + 1, by lia, by lia, fun i low high => ?_, Or.inl (by lia)⟩
        by_cases last : i = (m : Int) + 1
        · rw [last]
          exact next
        · exact below i low (by lia)
      · exact ⟨r, r_lo, by lia, below, Or.inr (by rw [full]; lia)⟩
    · exact ⟨r, r_lo, by lia, below, Or.inr above⟩

theorem increasing_from (v : List Int)
    (sorted : ∀ i : Int, 1 ≤ i → i + 1 ≤ v.length → v⟦i⟧ ≤ v⟦i + 1⟧) (i : Int) (j : Nat) (low : 1 ≤ i)
    (inside : i + j ≤ v.length) : v⟦i⟧ ≤ v⟦i + j⟧ := by
  induction j with
  | zero => simp
  | succ j ih =>
    have previous := ih (by lia)
    have step := sorted (i + j) (by lia) (by lia)
    rw [show i + ((j + 1 : Nat) : Int) = i + j + 1 by lia]
    lia

theorem lib_Base_Sort_searchsortedlast__vec_i64__i64.Realizable.proof :
    lib_Base_Sort_searchsortedlast__vec_i64__i64.Realizable := by
  rintro _ heap ⟨v_ref, v, x, rfl, stored, x_range, sorted⟩
  have steps : ∀ i : Int, 1 ≤ i → i + 1 ≤ v.length → v⟦i⟧ ≤ v⟦i + 1⟧ := fun i low high =>
    sorted i (mem_irange.mpr ⟨low, by lia⟩)
  obtain ⟨r, r_lo, r_hi, below, edge⟩ := boundary_below v x v.length (Nat.le_refl _)
  have length_range := stored.length
  have lowest : IntTy.i64.min ≤ 0 := by decide
  refine ⟨_, heap, v_ref, v, x, r, rfl, stored, stored, x_range, rfl, ?_, Frame.refl .., ⟨r_lo, r_hi⟩,
    fun i member => ?_, fun i member => ?_⟩
  · exact ⟨by lia, by have := length_range.2; lia⟩
  · have range := mem_irange.mp member
    exact below i range.1 range.2
  · have range := mem_irange.mp member
    rcases edge with full | above
    · lia
    · have chain := increasing_from v steps (r + 1) (i - (r + 1)).toNat (by lia) (by lia)
      rw [show r + 1 + ((i - (r + 1)).toNat : Int) = i by lia] at chain
      lia

end Partitions
