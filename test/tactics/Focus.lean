/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic

namespace FocusTest

def F (k : Int) : Prop := k * k ≥ 0

set_option maxHeartbeats 200000 in
example (nin op bb ip cnt : Int) (buf out : List Int) (f g : Int → Int)
    (h0 : 0 ≤ nin) (h1 : nin + 1 ≤ op)
    (r1 : IntTy.i64.InRange nin) (r2 : IntTy.i64.InRange op) (r3 : IntTy.i64.InRange bb)
    (r4 : IntTy.i64.InRange ip) (r5 : IntTy.i64.InRange cnt)
    (e1 : ∀ k, 0 ≤ k → k < nin → f k ≤ g k → g k < op → f (k + 1) ≤ g (k + 1) ∨ k + 1 = nin)
    (e2 : ∀ k, 0 ≤ k → k < op → (f k = 0 → g k = 0) → (g k = 0 → f k = 0) → F k)
    (e3 : ∀ j k, j ≤ k → k < op → f j ≤ f k → g j ≤ g k → f k - f j ≤ g k - g j ∨ j = k)
    (e4 : ∀ k, (k < nin → f k < 256) ∧ (nin ≤ k → k < op → g k < 256))
    (e5 : bb < 2 ^ 56 → ip ≤ nin + 64 → cnt ≤ 63 → 8 * (ip - 1) - cnt ≥ 0 → bb ≥ 0)
    (e6 : ∀ k, 0 ≤ k → k < buf.length → buf⟦k + 1⟧ < 256 ∧ 0 ≤ buf⟦k + 1⟧)
    (e7 : ∀ k, 0 ≤ k → k < out.length → out⟦k + 1⟧ = f k ∨ out⟦k + 1⟧ = g k) :
    (nin.toNat : Int) < op := by
  vjl_lia

example (i n : Int) (h : i < n) (r : IntTy.u8.InRange n) (e : ∀ k, k < i → F k) : i < 255 := by
  vjl_lia

example (i n : Int) (hn : n * n = 4) (hp : 0 < n) (e : ∀ k, k < i → F k) :
    Obl .overflow "f.entry.overflow" (i < i + n) := by
  vjl_lia

example (xs : List Int) (i : Int) (h : i + 1 ≤ 0) : i < xs.length := by
  vjl_lia [Nat.zero_le xs.length]

@[irreducible] def capacity : Int := 5

theorem capacity_eq : capacity = 5 := by unfold capacity; rfl

example (x : Int) (h : x < capacity) : x < 5 := by
  vjl_lia [capacity_eq]

example (x : Int) (h : x < capacity) : x < 5 := by
  have known := capacity_eq
  vjl_lia

example (x : Int) (b : Bool) (h : 0 ≤ x ∧ b = true) : 0 ≤ x + 1 := by
  vjl_lia

example (x : Int) (h1 : x < 0) (h2 : 0 < x) : False := by
  vjl_lia

example (x y : Int) (h1 : x < 0) (h2 : 0 < x) : y = 3 := by
  vjl_lia

example (x : Int) (h : 0 < x ∧ ∀ y : Int, y = y) : 0 ≤ x := by
  vjl_lia

example (x y : Int) (h1 : x < 0) : y = 3 ∨ True := by
  fail_if_success (apply Or.inl; vjl_lia)
  exact Or.inr trivial

end FocusTest
