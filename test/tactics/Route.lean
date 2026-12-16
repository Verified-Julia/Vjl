/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic

namespace RouteTest

example : (List.range 6).foldl (· + ·) 0 = 15 := by vjl_arith

/--
error: vjl_arith: cannot prove
  2 ^ 10 = 1000
-/
#guard_msgs in
example : (2 : Int) ^ 10 = 1000 := by vjl_arith

example (a b : Int) : (a + b) * (a + b) = a * a + 2 * a * b + b * b := by vjl_arith

example (a b : Int) (h : a = b + 1) : a * a = b * b + 2 * b + 1 := by vjl_arith

/--
error: vjl_arith: cannot prove
  x * y = y * x + 1
-/
#guard_msgs in
example (x y : Int) : x * y = y * x + 1 := by vjl_arith

example (y D : Int) (hD : 0 ≤ D) : 0 ≤ y * y * D := by vjl_arith

example (M : Int) (k : Nat) (h : 1 ≤ M) : 0 < 3 * M ^ k := by vjl_arith

example (k : Nat) : 0 < 18446744073709551617 ^ k := by vjl_arith

example (n i j : Nat) : (0 : Int) ≤ n * i + j := by vjl_arith

/--
error: vjl_arith: cannot prove
  0 ≤ x * y
-/
#guard_msgs in
example (x y : Int) : 0 ≤ x * y := by vjl_arith

example (t n A B K : Int) (h1 : t ≤ n) (h2 : n * (A * B) ≤ K) (h3 : 0 ≤ A * B) : t * (A * B) ≤ K := by
  vjl_arith

example (X D M n : Int) (h : n * X ≤ D * M) (hn : 1 ≤ n) (hX : 0 ≤ X) : X ≤ D * M := by vjl_arith

example (a b : Int) (h : 0 ≤ a) (h' : a < b) : a * a < b * b := by vjl_arith

example (n p L q c : Int) (hn : 1 ≤ n) (hq : p - n = n * q) (hc : L - n = n * c) (hqc : q < c) :
    p + n ≤ L := by
  vjl_arith

example (a c n : Int) (ha : 1 ≤ a) (ha2 : a ≤ n) (hc : 1 ≤ c) (hc2 : c ≤ n) :
    1 ≤ (a - 1) * n + c ∧ (a - 1) * n + c ≤ n * n := by
  vjl_arith

example {a c : Int} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a * a ≤ c * c) (h' : c < a) : False := by vjl_arith

example (a b : Int) (h : 0 ≤ a) (hb : a ≤ b) (h2 : b * b ≤ a * a) : a * a = b * b := by vjl_arith

/--
error: vjl_arith: cannot prove
  2 * a * b ≤ a * a + b * b
-/
#guard_msgs in
example (a b : Int) : 2 * a * b ≤ a * a + b * b := by vjl_arith

example (a b : Int) : 2 * a * b ≤ a * a + b * b := by vjl_arith [Route.mul_self_nonneg (a - b)]

/--
error: vjl_arith: cannot prove
  t * (A * B) ≤ K
-/
#guard_msgs in
set_option vjl.routeBudget 1 in
example (t n A B K : Int) (h1 : t ≤ n) (h2 : n * (A * B) ≤ K) (h3 : 0 ≤ A * B) : t * (A * B) ≤ K := by
  vjl_arith

example (n q c : Int) (hn : 1 ≤ n) (h : n * q < n * c) : Obl .bounds "bounds" (q < c) := by
  vjl_close2

example (x y : Int) : Obl .post "post" (x * y = y * x) := by
  vjl_close2

/--
trace: x y : Int
⊢ Obl Kind.post "post" (2 * x * y ≤ x * x + y * y)
-/
#guard_msgs in
example (x y : Int) : Obl .post "post" (2 * x * y ≤ x * x + y * y) := by
  vjl_close2
  trace_state
  vjl_close2 [Route.mul_self_nonneg (x - y)]

example (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (_ : x0 = 0 ∨ x0 = 1) (_ : x1 = 0 ∨ x1 = 1) (_ : x2 = 0 ∨ x2 = 1)
    (_ : x3 = 0 ∨ x3 = 1) (_ : x4 = 0 ∨ x4 = 1) (_ : x5 = 0 ∨ x5 = 1) (_ : x6 = 0 ∨ x6 = 1) (_ : x7 = 0 ∨ x7 = 1) :
    Obl .inv "inv.sum" (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ 8) := by
  vjl_close2

/--
trace: x0 x1 x2 x3 x4 x5 x6 x7 : Int
x✝⁷ : x0 = 0 ∨ x0 = 1
x✝⁶ : x1 = 0 ∨ x1 = 1
x✝⁵ : x2 = 0 ∨ x2 = 1
x✝⁴ : x3 = 0 ∨ x3 = 1
x✝³ : x4 = 0 ∨ x4 = 1
x✝² : x5 = 0 ∨ x5 = 1
x✝¹ : x6 = 0 ∨ x6 = 1
x✝ : x7 = 0 ∨ x7 = 1
⊢ Obl Kind.inv "inv.sum" (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ 8)
-/
#guard_msgs in
example (x0 x1 x2 x3 x4 x5 x6 x7 : Int) (_ : x0 = 0 ∨ x0 = 1) (_ : x1 = 0 ∨ x1 = 1) (_ : x2 = 0 ∨ x2 = 1)
    (_ : x3 = 0 ∨ x3 = 1) (_ : x4 = 0 ∨ x4 = 1) (_ : x5 = 0 ∨ x5 = 1) (_ : x6 = 0 ∨ x6 = 1) (_ : x7 = 0 ∨ x7 = 1) :
    Obl .inv "inv.sum" (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 ≤ 8) := by
  set_option vjl.omegaBudget 40 in vjl_close2
  trace_state
  unfold Obl
  lia

end RouteTest
