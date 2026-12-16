/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Exec

namespace Vjl

abbrev Measure := List Nat

namespace Measure

def lt : Measure → Measure → Prop
  | a :: as, b :: bs => a < b ∨ (a = b ∧ lt as bs)
  | _ :: _, [] => True
  | [], _ => False

def maxLength : Nat := 8

def Lt (a b : Measure) : Prop := a.length ≤ maxLength ∧ lt a b

private def LtK (k : Nat) (a b : Measure) : Prop := a.length ≤ k ∧ lt a b

private theorem acc_cons {k : Nat} (ih : ∀ a, Acc (LtK k) a) :
    ∀ (x : Nat) (as : Measure), Acc (LtK (k + 1)) (x :: as) := by
  intro x
  induction x using Nat.strongRecOn with
  | _ x ihx =>
    intro as
    induction ih as with
    | intro as _ ihas =>
      constructor
      intro y hy
      match y, hy with
      | [], ⟨_, h⟩ => exact absurd h (by simp [lt])
      | b :: bs, ⟨hl, h⟩ =>
        have hbs : bs.length ≤ k := by simpa using hl
        rcases (show b < x ∨ (b = x ∧ lt bs as) from h) with hlt | ⟨rfl, htail⟩
        · exact ihx b hlt bs
        · exact ihas bs ⟨hbs, htail⟩

private theorem acc_all : ∀ (k : Nat) (a : Measure), Acc (LtK k) a := by
  intro k
  induction k with
  | zero =>
    intro a
    constructor
    intro y hy
    match y, hy with
    | [], ⟨_, h⟩ => exact absurd h (by simp [lt])
    | _ :: _, ⟨hl, _⟩ => simp at hl
  | succ k ih =>
    intro a
    match a with
    | x :: as => exact acc_cons ih x as
    | [] =>
      constructor
      intro y hy
      match y, hy with
      | [], ⟨_, h⟩ => exact absurd h (by simp [lt])
      | b :: bs, _ => exact acc_cons ih b bs

theorem wf : WellFounded Lt := ⟨acc_all maxLength⟩

end Measure

structure FnSpec where
  pre : List Value → Heap → Prop
  post : List Value → Heap → Value → Heap → Prop
  variant : List Value → Heap → Measure → Prop := fun _ _ m => m = []

def Correct (P : Program) (f : Nat) (s : FnSpec) : Prop :=
  ∀ args h, s.pre args h → ∀ o, ∃ fuel,
    (∃ v h', call P o fuel f args h = .ok v h' ∧ s.post args h v h') ∨
    ∃ r h', call P o fuel f args h = .exhausted r h'

def Deterministic (p : Library) : Prop := ∀ o o', p o = p o'

def LibSpec (p : Library) (s : FnSpec) : Prop :=
  ∀ o args h, s.pre args h → ∃ v h', p o args h = .ok v h' ∧ s.post args h v h'

def Implements (s : FnSpec) (self : Value) (lib : FnSpec) : Prop :=
  ∀ args h, lib.pre args h →
    s.pre (self :: args) h ∧ ∀ v h', s.post (self :: args) h v h' → lib.post args h v h'

end Vjl
