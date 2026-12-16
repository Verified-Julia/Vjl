/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Traversal
import Mathlib.Data.Fintype.Card

namespace Orbmod2.Traversal

variable {V G : Type*}

def within (act : G → V → V) (x y : V) : Nat → Prop
  | 0 => x = y
  | d + 1 => x = y ∨ ∃ g, within act (act g x) y d

theorem within.refl (act : G → V → V) (x : V) (d : Nat) : within act x x d := by
  cases d with
  | zero => rfl
  | succ => exact Or.inl rfl

theorem within.reach {act : G → V → V} {x y : V} {d : Nat} (h : within act x y d) :
    Reach act x y := by
  induction d generalizing x with
  | zero => exact (h : x = y) ▸ Relation.ReflTransGen.refl
  | succ _ ih =>
    rcases h with rfl | ⟨g, tail⟩
    · exact .refl
    · exact (ih tail).head ⟨g, rfl⟩

theorem within.succ {act : G → V → V} {x y : V} {d : Nat} (h : within act x y d) :
    within act x y (d + 1) := by
  induction d generalizing x with
  | zero => exact Or.inl h
  | succ _ ih =>
    rcases h with rfl | ⟨g, tail⟩
    · exact Or.inl rfl
    · exact Or.inr ⟨g, ih tail⟩

theorem within_iff_reach [Fintype V] (act : G → V → V) (x y : V) :
    within act x y (Fintype.card V - 1) ↔ Reach act x y := by
  classical
  refine ⟨within.reach, ?_⟩
  let ball (d : Nat) := Finset.univ.filter (fun v => within act v y d)
  have mem {d : Nat} {v : V} : v ∈ ball d ↔ within act v y d := by simp [ball]
  have mono (d : Nat) : ball d ⊆ ball (d + 1) := fun _ h => mem.mpr (mem.mp h).succ
  have stable (d : Nat) (eq : ball d = ball (d + 1)) :
      ∀ v, Reach act v y → v ∈ ball d := by
    have pull {u v : V} (path : Reach act u v) : v ∈ ball d → u ∈ ball d := by
      induction path with
      | refl => exact id
      | tail _ edge ih =>
        obtain ⟨g, rfl⟩ := edge
        intro h
        apply ih
        rw [eq]
        exact mem.mpr (Or.inr ⟨g, mem.mp h⟩)
    exact fun _ path => pull path (mem.mpr (within.refl act y d))
  have growth (d : Nat) : (∀ v, Reach act v y → v ∈ ball d) ∨ d + 1 ≤ (ball d).card := by
    induction d with
    | zero => exact Or.inr (Finset.card_pos.mpr ⟨y, mem.mpr rfl⟩)
    | succ d ih =>
      rcases ih with complete | large
      · exact Or.inl fun v p => mono d (complete v p)
      · by_cases eq : ball d = ball (d + 1)
        · exact Or.inl fun v p => mono d (stable d eq v p)
        · exact Or.inr (Nat.succ_le_of_lt (lt_of_le_of_lt large
            (Finset.card_lt_card (lt_of_le_of_ne (mono d) eq))))
  intro path
  rcases growth (Fintype.card V - 1) with complete | large
  · exact mem.mp (complete x path)
  · have positive : 0 < Fintype.card V := Fintype.card_pos_iff.mpr ⟨y⟩
    have full : ball (Fintype.card V - 1) = Finset.univ :=
      Finset.eq_of_subset_of_card_le (Finset.subset_univ _) (by rw [Finset.card_univ]; lia)
    exact mem.mp (full ▸ Finset.mem_univ x)

end Orbmod2.Traversal
