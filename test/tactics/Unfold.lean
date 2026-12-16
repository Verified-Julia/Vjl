/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic

namespace UnfoldTest

structure Range (a b : Int) (xs : List Int) : Prop where
  lo : 0 ≤ a
  hi : a ≤ b
  len : xs.length = b

@[vjl_inv] def Sorted2 (x y z : Int) : Prop := x ≤ y ∧ y ≤ z

/--
trace: case «inv.loop1.lo»
a b : Int
xs : List Int
h : a < b
lo : 0 ≤ a
hi : a ≤ b
len : ↑xs.length = b
⊢ Obl Kind.inv "inv.loop1.lo" (0 ≤ a + 1)

case «inv.loop1.hi»
a b : Int
xs : List Int
h : a < b
lo : 0 ≤ a
hi : a ≤ b
len : ↑xs.length = b
⊢ Obl Kind.inv "inv.loop1.hi" (a + 1 ≤ b)

case «inv.loop1.len»
a b : Int
xs : List Int
h : a < b
lo : 0 ≤ a
hi : a ≤ b
len : ↑xs.length = b
⊢ Obl Kind.inv "inv.loop1.len" (↑xs.length = b)
-/
#guard_msgs in
example (a b : Int) (xs : List Int) (L : Range a b xs) (h : a < b) :
    Obl .inv "inv.loop1" (Range (a + 1) b xs) := by
  vjl_unfold
  trace_state
  all_goals lia

/--
trace: case «post.1»
x y : Int
⊢ Obl Kind.post "post.1" (x ≤ x)

case «post.2»
x y : Int
⊢ Obl Kind.post "post.2" (y = y)

case «post.3»
x y : Int
⊢ Obl Kind.post "post.3" (0 ≤ 1)
-/
#guard_msgs in
example (x y : Int) : Obl .post "post" (x ≤ x ∧ y = y ∧ 0 ≤ 1) := by
  vjl_unfold
  trace_state
  all_goals lia

/--
trace: x : Int
h1 : 1 ≤ x
h2 : x ≤ 2
⊢ Obl Kind.bounds "bounds" (1 ≤ x ∧ x ≤ 2)
-/
#guard_msgs in
example (x : Int) (h1 : 1 ≤ x) (h2 : x ≤ 2) : Obl .bounds "bounds" (1 ≤ x ∧ x ≤ 2) := by
  vjl_unfold
  trace_state
  exact ⟨h1, h2⟩

/--
trace: case «inv.loop2.1»
x y z : Int
s₁ : x ≤ y
s₂ : y ≤ z
⊢ Obl Kind.inv "inv.loop2.1" (x ≤ y)

case «inv.loop2.2»
x y z : Int
s₁ : x ≤ y
s₂ : y ≤ z
⊢ Obl Kind.inv "inv.loop2.2" (y ≤ z + 1)
-/
#guard_msgs in
example (x y z : Int) (s : Sorted2 x y z) : Obl .inv "inv.loop2" (Sorted2 x y (z + 1)) := by
  vjl_unfold
  trace_state
  all_goals lia

/--
trace: case «h.lo»
a : Int
xs : List Int
h0₁ : 0 ≤ a
h0₂ : a ≤ ↑xs.length
⊢ 0 ≤ a

case «h.hi»
a : Int
xs : List Int
h0₁ : 0 ≤ a
h0₂ : a ≤ ↑xs.length
⊢ a ≤ ↑xs.length

case «h.len»
a : Int
xs : List Int
h0₁ : 0 ≤ a
h0₂ : a ≤ ↑xs.length
⊢ ↑xs.length = ↑xs.length
-/
#guard_msgs in
example (a : Int) (xs : List Int) (h0 : 0 ≤ a ∧ a ≤ xs.length) : Range a xs.length xs := by
  refine ?h
  vjl_unfold
  trace_state
  all_goals lia

@[vjl_inv] def Window3 (x y z : Int) : Prop := x ≤ y ∧ y ≤ z ∧ 0 ≤ x

/--
trace: x y z : Int
pre₁ : x ≤ y
pre₂ : y ≤ z
pre₃ : 0 ≤ x
⊢ Obl Kind.post "post" (0 ≤ z)
-/
#guard_msgs in
example (x y z : Int) (pre : Window3 x y z) : Obl .post "post" (0 ≤ z) := by
  vjl_unfold
  trace_state
  lia

end UnfoldTest
