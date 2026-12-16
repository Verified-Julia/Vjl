/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic

namespace CondTest

def low (x : Int) : Prop := x < 8

instance lowDec (x : Int) : Decidable (low x) := Int.decLt x 8

def kind (x : Int) : Int := if low x then 1 else 2

vjl_spec_cases kind

/-- info: CondTest.kind.if_pos (x : Int) (h : low x) : kind x = 1 -/
#guard_msgs in
#check kind.if_pos

/-- info: CondTest.kind.if_neg (x : Int) (h : ¬low x) : kind x = 2 -/
#guard_msgs in
#check kind.if_neg

example (x : Int) (h : x < 8) : kind x + 1 = 2 := by
  rw [kind.if_pos x h]
  rfl

example (x a b : Int) (h : x < 8) : (@ite Int (x < 8) (lowDec x) a b) = a := by
  vjl_if h

example (x a b : Int) (h : ¬x < 8) : (if low x then a else b) + 0 = b := by
  vjl_if h
  lia

example (x : Int) (h : ¬low x) (k : Int) (hk : k = (if low x then 1 else 2)) : k = 2 := by
  rw [hk]
  vjl_if h

/-- error: vjl_if: the goal has no `if` on
  x = 3 -/
#guard_msgs in
example (x a b : Int) (h : x = 3) : (if low x then a else b) = a := by
  vjl_if h

end CondTest
