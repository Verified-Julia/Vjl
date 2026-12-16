/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic

namespace CloseTest

def reading (x : Int) := x

example (x : Int) : Obl .post "read.post" (x = reading x) := by
  vjl_close2

set_option trace.vjl.profile true in
example (x : Int) (h : 0 ≤ x) : Obl .bounds "profile.bounds" (0 ≤ x) := by
  vjl_close2

example (i n : Int) (xs : List Int) (h1 : IntTy.i64.InRange xs.length) (h0 : 0 ≤ i) (h2 : i < n)
    (h3 : n = xs.length) : Obl .overflow "overflow" (IntTy.i64.InRange (i + 1)) := by
  vjl_close2

example (x : Int) (lo : 0 ≤ x) (hi : x < IntTy.i64.max) : IntTy.i64.InRange (x + 1) := by
  vjl_close2

example (x : Int) (lo : IntTy.i128.min < x) (hi : x ≤ IntTy.i128.max) : IntTy.i128.InRange (x - 1) := by
  vjl_close2

open Lean.Elab.Tactic in
example (i : Int) (lo : 1 ≤ i) (hi : i < 2 ^ 31) :
    IntTy.i64.InRange (((i - 1) * i).tdiv 2 + i) := by
  run_tac liftMetaTactic1 fun goal => do Stage.nonlinear (← Stage.mkCloser #[]) goal

example (x : Int) (lo : 0 ≤ x) (hi : x < IntTy.u64.max) : IntTy.u64.wrap (x + 1) = x + 1 := by
  apply IntTy.wrap_eq_self
  lia

example (i : Int) (xs : List Int) (h1 : 0 ≤ i) (h2 : i < xs.length) :
    Obl .bounds "bounds" (1 ≤ i + 1 ∧ i + 1 ≤ xs.length) := by
  vjl_close2

example (t : IntTy) (xs : List Int) (elements : ∀ x ∈ xs, t.InRange x)
    (i : Int) (lo : 0 ≤ i) (hi : i < xs.length) : t.InRange xs⟦i + 1⟧ := by
  vjl_close2

example (i : Int) (left right : List Int) (pre : ∀ k ∈ irange 1 right.length, 1 ≤ right⟦k⟧ ∧ right⟦k⟧ ≤ left.length)
    (h1 : 0 ≤ i) (h2 : i < right.length) :
    Obl .bounds "bounds" (1 ≤ right⟦i + 1⟧ ∧ right⟦i + 1⟧ ≤ left.length) := by
  vjl_close2

example (i x : Int) (xs ys : List Int) (h : xs.length = ys.length) :
    Obl .inv "inv.len" ((xs.set (i - 1).toNat x).length = ys.length) := by
  vjl_close2

example (i n : Int) (h : i < n) :
    Obl .measure "measure" (Measure.Lt [0, (n - (i + 1)).toNat] [0, (n - i).toNat]) := by
  vjl_close2

example (xs ys : List Int) : Obl .inv "inv.done" (∀ k ∈ irange 1 0, xs⟦k⟧ = ys⟦k⟧) := by
  vjl_close2

example (i : Int) (xs : List Int) (h : i = xs.length) :
    Obl .post "post" ((i = 0 ∧ xs = []) ∨ (0 ≤ i)) := by
  vjl_close2

example (x : Int) (h : x ≠ 0) : Obl .div "div" (x ≠ 0) := by
  vjl_close2

example (v : List Int) (i j a b : Int) (hi : 1 ≤ i ∧ i ≤ v.length) (hj : 1 ≤ j ∧ j ≤ v.length) :
    Obl .post "post" (((v.set (i - 1).toNat a).set (j - 1).toNat b)⟦j⟧ = b) := by
  vjl_close2

example (v : List Int) (i j : Int) (hi : 1 ≤ i ∧ i ≤ v.length) (hj : 1 ≤ j ∧ j ≤ v.length) :
    Obl .post "post" (((v.set (i - 1).toNat v⟦j⟧).set (j - 1).toNat v⟦i⟧)⟦i⟧ = v⟦j⟧) := by
  vjl_close2

example (v : List Int) (x i : Int) (seen : ∀ k ∈ irange 1 (i - 1), v⟦k⟧ ≠ x)
    (h : ¬v⟦i⟧ = x) : Obl .inv "inv.seen" (∀ k ∈ irange 1 i, v⟦k⟧ ≠ x) := by
  vjl_close2

def f (xs : List Int) : List Int := xs.drop 1

theorem f_le (xs : List Int) : (f xs).length ≤ xs.length := by simp [f]

/--
trace: xs : List Int
h : xs.length ≤ 10
⊢ Obl Kind.pre "pre" ((f xs).length ≤ 10)
-/
#guard_msgs in
example (xs : List Int) (h : xs.length ≤ 10) : Obl .pre "pre" ((f xs).length ≤ 10) := by
  vjl_close2
  trace_state
  vjl_close2 [f_le]

/--
trace: xs : List Int
h : xs.length ≤ 10
this : (f xs).length ≤ xs.length
⊢ Obl Kind.pre "pre" ((f xs).length ≤ 10)
-/
#guard_msgs in
example (xs : List Int) (h : xs.length ≤ 10) : Obl .pre "pre" ((f xs).length ≤ 10) := by
  vjl_use2 [f_le]
  trace_state
  lia

example (x y : Int) : Obl .post "post" (x * y = y * x) := by
  vjl_close2

def Hidden (p : Prop) : Prop := p

example (x0 x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 : Int)
    (_ : x0 = 0 ∨ x0 = 1) (_ : x1 = 0 ∨ x1 = 1) (_ : x2 = 0 ∨ x2 = 1) (_ : x3 = 0 ∨ x3 = 1) (_ : x4 = 0 ∨ x4 = 1) (_ : x5 = 0 ∨ x5 = 1) (_ : x6 = 0 ∨ x6 = 1) (_ : x7 = 0 ∨ x7 = 1) (_ : x8 = 0 ∨ x8 = 1) (_ : x9 = 0 ∨ x9 = 1) (_ : x10 = 0 ∨ x10 = 1) (_ : x11 = 0 ∨ x11 = 1) (_ : x12 = 0 ∨ x12 = 1) (_ : x13 = 0 ∨ x13 = 1)
    (hh : Hidden (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 ≤ 14)) :
    Obl .inv "inv.sum" (x0 + x1 + x2 + x3 + x4 + x5 + x6 + x7 + x8 + x9 + x10 + x11 + x12 + x13 ≤ 14) := by
  vjl_close2
  exact hh

example (x : Int) : IntTy.i64.wrap (BitOp.apply .i64 .and x 1) = x % 2 := by vjl_close2

example (x : Int) (h : IntTy.u8.InRange x) :
    Obl .convert "shift.convert" (0 ≤ (32 : Int) ∧ ((32 : Int) < IntTy.i32.bits ∨
      IntTy.i32.bits ≤ (32 : Int) % 2 ^ IntTy.i32.bits)) := by
  vjl_auto2

example (n : Int) :
    Obl .overflow "shift.overflow" (IntTy.i64.InRange (-IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.and n 63))) := by
  vjl_close2

structure Win (d : List Int) (b i c : Int) : Prop where
  lo : 0 ≤ b
  hi : b < 2 ^ 20
  pos : i ≤ c

example (d : List Int) (b i c j : Int) (w : Win d b i c) (hj : j = i + 0) (h : 0 ≤ c) :
    Obl .pre "pre.g" (0 ≤ c ∧ Win d b j c) := by
  vjl_close2

def Fits (d : List Int) (b i : Int) : Prop := b ≤ d.length + i

example (d : List Int) (b i j : Int) (f : Fits d b i) (hj : i = j - 1 + 1) : Obl .pre "pre.f" (Fits d b j) := by
  vjl_close2

end CloseTest
