/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sym
import Vjl.Proof.Bitwise
open Vjl Vjl.Logic

namespace PrimsTest

variable (x y i : Int) (r q : Nat) (xs : List Int) (st : St) (p p' : Prop) (b c : Bool)

def st₀ (r : Nat) (xs : List Int) : St := ⟨[], [.vec (.int .i64) r xs .entry 0], [], 1⟩

def st₂ (r q : Nat) (xs : List Int) : St :=
  ⟨[], [.vec (.int .i64) r xs .entry 0, .vec (.int .i64) q [] .entry 0], [], 1⟩

noncomputable def sym := PrimTag.sym []

example : sym (.structOfTuple 3) [.tuple [.int .i64 x, .lit b]] st =
    .ok (.struct 3 [.int .i64 x, .lit b]) st := rfl

example : sym (.add .i64) [.int .i64 x, .int .i64 y] st =
    .obl .overflow "" (IntTy.i64.InRange (x + y)) (.ok (.int .i64 (x + y)) st) := rfl

example : sym (.sub .i32) [.int .i32 x, .int .i32 y] st =
    .obl .overflow "" (IntTy.i32.InRange (x - y)) (.ok (.int .i32 (x - y)) st) := rfl

example : sym (.mul .i64) [.int .i64 x, .int .i64 y] st =
    .obl .overflow "" (IntTy.i64.InRange (x * y)) (.ok (.int .i64 (x * y)) st) := rfl

example : sym (.neg .i64) [.int .i64 x] st =
    .obl .overflow "" (IntTy.i64.InRange (-x)) (.ok (.int .i64 (-x)) st) := rfl

example : sym (.div .i64) [.int .i64 x, .int .i64 y] st =
    .obl .div "" (y ≠ 0 ∧ IntTy.i64.InRange (x.tdiv y)) (.ok (.int .i64 (x.tdiv y)) st) := rfl

example : sym (.fld .i64) [.int .i64 x, .int .i64 y] st =
    .obl .div "" (y ≠ 0 ∧ IntTy.i64.InRange (x.fdiv y)) (.ok (.int .i64 (x.fdiv y)) st) := rfl

example : sym (.rem .i64) [.int .i64 x, .int .i64 y] st =
    .obl .div "" (y ≠ 0) (.ok (.int .i64 (x.tmod y)) st) := rfl

example : sym (.mod .i64) [.int .i64 x, .int .i64 y] st =
    .obl .div "" (y ≠ 0) (.ok (.int .i64 (x.fmod y)) st) := rfl

example : sym (.rem .i64) [.int .i32 x, .int .i64 y] st = .stuck := rfl

example : sym (.min .i64) [.int .i64 x, .int .i64 y] st = .ok (.int .i64 (min x y)) st := rfl

example : sym (.max .i64) [.int .i64 x, .int .i64 y] st = .ok (.int .i64 (max x y)) st := rfl

example : sym (.wrapTo .u8) [.int .i64 x] st = .ok (.int .u8 (IntTy.u8.wrap x)) st := rfl

example : sym (.toInt .i32) [.big x] st =
    .obl .convert "" (IntTy.i32.InRange x) (.ok (.int .i32 x) st) := rfl

example : sym .toBig [.int .i64 x] st = .ok (.big x) st := rfl

example : sym .lt [.int .i64 x, .big y] st = .ok (.prop .cond (x < y)) st := rfl

example : sym .le [.int .i64 x, .int .i64 y] st = .ok (.prop .cond (x ≤ y)) st := rfl

example : sym .eq [.big x, .big y] st = .ok (.prop .cond (x = y)) st := rfl

example : sym .ne [.int .i64 x, .int .i64 y] st = .ok (.prop .cond (x ≠ y)) st := rfl

example : sym (.swap .le) [.int .i64 x, .int .i64 y] st = .ok (.prop .cond (y ≤ x)) st := rfl

example : sym .bigAdd [.big x, .int .i64 y] st = .ok (.big (x + y)) st := rfl

example : sym .bigAdd [.int .i64 x, .int .i64 y] st = .stuck := rfl

example : sym .bigSub [.big x, .big y] st = .ok (.big (x - y)) st := rfl

example : sym .bigMul [.int .i64 x, .big y] st = .ok (.big (x * y)) st := rfl

example : sym (.abs .i64) [.int .i64 x] st =
    .obl .overflow "" (IntTy.i64.InRange (if x < 0 then -x else x))
      (.ok (.int .i64 (if x < 0 then -x else x)) st) := rfl

example : sym .bigAbs [.big x] st = .ok (.big (if x < 0 then -x else x)) st := rfl

example : sym .bigPow [.big x, .int .i64 y] st =
    .obl .domain "" (0 ≤ y) (.ok (.big (x ^ y.toNat)) st) := rfl

example : sym .bigPow [.big x, .big y] st = .stuck := rfl

example : sym .bigNeg [.big x] st = .ok (.big (-x)) st := rfl

example : sym .bigDiv [.big x, .big y] st = .obl .div "" (y ≠ 0) (.ok (.big (x.tdiv y)) st) := rfl

example : sym .bigRem [.big x, .big y] st = .obl .div "" (y ≠ 0) (.ok (.big (x.tmod y)) st) := rfl

example : sym .bigFld [.big x, .big y] st = .obl .div "" (y ≠ 0) (.ok (.big (x.fdiv y)) st) := rfl

example : sym .bigMod [.big x, .big y] st = .obl .div "" (y ≠ 0) (.ok (.big (x.fmod y)) st) := rfl

example : sym .not [.prop .bounds p] st = .ok (.prop .bounds (¬p)) st := rfl

example : sym .not [.lit true] st = .ok (.lit false) st := rfl

example : sym .and [.prop .cond p, .prop .cond p'] st = .ok (.prop .cond (p ∧ p')) st := rfl

example : sym .or [.lit false, .lit c] st = .ok (.lit c) st := rfl

example : sym .boolEq [.prop .cond p, .prop .bounds p'] st = .ok (.prop .cond (p ↔ p')) st := rfl

example : sym .boolEq [.lit true, .lit c] st = .ok (.lit c) st := rfl

example : sym .boolEq [.lit true, .prop .cond p] st = .ok (.prop .cond (true = true ↔ p)) st := rfl

example : sym .egal [.nothing, .nothing] st = .ok (.lit true) st := rfl

example : sym .egal [.tuple [.int .i64 x], .nothing] st = .ok (.lit false) st := rfl

example : sym .egal [.int .i64 x, .int .i64 y] st = .ok (.prop .cond (x = y)) st := rfl

example : sym .egal [.int .i64 x, .int .i32 y] st = .ok (.lit false) st := rfl

example : sym .egal [.big x, .nothing] st = .stuck := rfl

example : sym .egal [.obj 0, .obj 1] (st₂ r q xs) = .ok (.prop .cond (r = q)) (st₂ r q xs) := rfl

example : sym (.guardDiv .i64) [.int .i64 x, .int .i64 y] st =
    .ok (.prop .div (y ≠ 0 ∧ IntTy.i64.InRange (x.tdiv y))) st := rfl

example : sym (.guardFld .i64) [.int .i64 x, .int .i64 y] st =
    .ok (.prop .div (y ≠ 0 ∧ IntTy.i64.InRange (x.fdiv y))) st := rfl

example : sym .guardNonzero [.big x, .big y] st = .ok (.prop .div (y ≠ 0)) st := rfl

example : sym (.guardToInt .i8) [.int .i64 x] st = .ok (.prop .convert (IntTy.i8.InRange x)) st := rfl

example : sym .guardIndex [.obj 0, .int .i64 i] (st₀ r xs) =
    .ok (.prop .bounds (1 ≤ i ∧ i ≤ (xs.length : Int))) (st₀ r xs) := rfl

example : sym .guardIndex [.obj 0, .struct 1 [.int .i64 x, .int .i64 y]] (st₀ r xs) =
    .ok (.prop .bounds (y < x ∨ (1 ≤ x ∧ y ≤ xs.length))) (st₀ r xs) := rfl

example : sym (.bit2 .and .i64) [.int .i64 x, .int .i64 1] st =
    .ok (.int .i64 (x % 2)) st := by
  change Out.ok (.int .i64 (IntTy.i64.wrap (BitOp.apply .i64 .and x 1))) _ = _
  rw [BitOp.and_one]

example (count : 0 ≤ i ∧ i < IntTy.i32.bits) : sym (.bit2 .shl .i32) [.int .i32 x, .int .u16 i] st =
    .ok (.int .i32 (IntTy.i32.readWord (IntTy.i32.word x <<< i.toNat))) st := by
  change Out.ok (.int .i32 (IntTy.i32.wrap (BitOp.apply .i32 .shl x i))) _ = _
  rw [BitOp.shl_word _ _ _ count]

example : sym (.bit2 .shl .i32) [.int .i32 x, .int .i64 i] st =
    .obl .convert "" (0 ≤ i ∧ (i < IntTy.i32.bits ∨ IntTy.i32.bits ≤ i % 2 ^ IntTy.i32.bits))
      (.ok (.int .i32 (IntTy.i32.wrap (BitOp.apply .i32 .shl x i))) st) := rfl

example : sym (.bit1 .ones .i64) [.int .i64 x] st =
    .ok (.int .i64 ((IntTy.i64.word x).cpop.toNat : Int)) st := by
  change Out.ok (.int .i64 (IntTy.i64.wrap (BitFn.apply .i64 .ones x))) _ = _
  rw [BitFn.ones_word]

example (t : IntTy) : t.wrap (BitFn.apply t .not (t.wrap (BitOp.apply t .or x y))) =
    t.wrap (BitOp.apply t .and (t.wrap (BitFn.apply t .not x)) (t.wrap (BitFn.apply t .not y))) := by
  simp only [BitFn.not_word, BitOp.or_word, BitOp.and_word, IntTy.word_readWord, BitVec.not_or]

example : (3 : Int) ≤ IntTy.u16.wrap (BitFn.apply .u16 .trailing x) ↔
    8 ∣ (IntTy.u16.word x).toNat :=
  BitFn.le_trailing_word (t := .u16) x (j := 3) (by decide)

example : sym .guardIndex [.obj 0, .int .i64 x, .int .i64 i] (st₀ r xs) =
    .ok (.prop .bounds (1 ≤ i ∧ i ≤ (xs.length : Int))) (st₀ r xs) := rfl

example : sym .guardNonempty [.obj 0] (st₀ r xs) = .ok (.prop .bounds (xs.length ≠ 0)) (st₀ r xs) := rfl

example : sym .tuple [.int .i64 x, .nothing] st = .ok (.tuple [.int .i64 x, .nothing]) st := rfl

example : sym (.struct 5) [.int .i64 x] st = .ok (.struct 5 [.int .i64 x]) st := rfl

example : sym (.field 2) [.tuple [.int .i64 x, .big y]] st = .ok (.big y) st := rfl

example : sym (.field 3) [.tuple [.int .i64 x, .big y]] st = .stuck := rfl

example : sym (.indexedIterate 1) [.tuple [.big y]] st =
    .obl .overflow "" (IntTy.i64.InRange ((1 : Nat) + 1)) (.ok (.tuple [.big y, .int .i64 ((1 : Nat) + 1)]) st) :=
  rfl

example : sym (.unitRange .i64) [.int .i64 x, .int .i64 y] st =
    .ok (.struct 1 [.int .i64 x, .int .i64 (max y (x - 1))]) st := rfl

example : sym (.unitRange .i64) [.int .i32 x, .int .i64 y] st = .stuck := rfl

example : sym (.rangeFirst .i64) [.struct 1 [.int .i64 x, .int .i64 y]] st =
    .both (.hyp (y < x) (.ok .nothing st)) (.hyp (¬y < x) (.ok (.tuple [.int .i64 x, .int .i64 x]) st)) := rfl

example : sym (.rangeNext .i64) [.struct 1 [.int .i64 x, .int .i64 y], .int .i64 i] st =
    .both (.hyp (i = y) (.ok .nothing st))
      (.hyp (¬i = y) (.obl .overflow "" (IntTy.i64.InRange (i + 1))
        (.ok (.tuple [.int .i64 (i + 1), .int .i64 (i + 1)]) st))) := rfl

example : sym .oneTo [.int .i64 x] st = .ok (.struct 3 [.int .i64 (max x 0)]) st := rfl

example : sym .oneToFirst [.struct 3 [.int .i64 y]] st =
    .both (.hyp (y < 1) (.ok .nothing st)) (.hyp (¬y < 1) (.ok (.tuple [.int .i64 1, .int .i64 1]) st)) := rfl

example : sym .oneToNext [.struct 3 [.int .i64 y], .int .i64 i] st =
    .both (.hyp (i = y) (.ok .nothing st))
      (.hyp (¬i = y) (.obl .overflow "" (IntTy.i64.InRange (i + 1))
        (.ok (.tuple [.int .i64 (i + 1), .int .i64 (i + 1)]) st))) := rfl

example : sym (.vecEmpty (.int .i64)) [] (st₀ r xs) =
    .ref "empty_ref" fun ρ => .ok (.obj 1)
      ⟨[], [.vec (.int .i64) r xs .entry 0, .vec (.int .i64) ρ [] (.alloc 1) 1], [], 2⟩ := rfl

example : sym .vecLength [.obj 0] (st₀ r xs) = .ok (.int .i64 (xs.length : Int)) (st₀ r xs) := rfl

example : sym .vecIsEmpty [.obj 0] (st₀ r xs) = .ok (.prop .cond (xs.length = 0)) (st₀ r xs) := rfl

example : sym .vecGet [.obj 0, .int .i64 i] (st₀ r xs) =
    .obl .bounds "" (1 ≤ i ∧ i ≤ (xs.length : Int)) (.ok (.int .i64 xs⟦i⟧) (st₀ r xs)) := rfl

example : sym .vecGet [.obj 1, .int .i64 i] (st₀ r xs) = .stuck := rfl

example : sym .vecSet [.obj 0, .int .i64 x, .int .i64 i] (st₀ r xs) =
    .obl .bounds "" (1 ≤ i ∧ i ≤ (xs.length : Int))
      (.ok (.obj 0) ⟨[], [.vec (.int .i64) r (xs.set (i - 1).toNat x) .entry 0], [0], 1⟩) := rfl

example : sym .vecSet [.obj 0, .int .i64 x, .int .i64 i] (st₂ r q xs) =
    .obl .bounds "" (1 ≤ i ∧ i ≤ (xs.length : Int))
      (.obl .alias "" (r ≠ q) (.ok (.obj 0)
        ⟨[], [.vec (.int .i64) r (xs.set (i - 1).toNat x) .entry 0, .vec (.int .i64) q [] .entry 0],
          [0], 1⟩)) := rfl

example : differentHeads (.vec (.element 20 .raw) r [] .entry 0)
    (.vec (.element 21 .raw) q [] .entry 0) = true := rfl

example : differ (.vecvec (.int .i64) r [q] [xs] .entry 0)
    (.vec (.int .i64) q xs .entry 0) = false := rfl

example : differ (.vecvec (.int .i64) r [q] [xs] .entry 0)
    (.vec .float q [] .entry 0) = true := rfl

example : sym .vecSet [.obj 0, .big x, .int .i64 i] (st₀ r xs) = .stuck := rfl

example : sym (.vecPush 20) [.obj 0, .int .i64 x] (st₀ r xs) =
    .obl .overflow "" ((xs.length : Int) < 20)
      (.ok (.obj 0) ⟨[], [.vec (.int .i64) r (xs ++ [x]) .entry 0], [0], 1⟩) := rfl

example : sym .vecCopy [.obj 0] (st₀ r xs) =
    .ref "copy_ref" fun ρ => .ok (.obj 1)
      ⟨[], [.vec (.int .i64) r xs .entry 0, .vec (.int .i64) ρ xs (.alloc 1) 1], [], 2⟩ := rfl

def sqS : TSpec where
  name := "sq"
  sig := { params := [.int .i64], names := ["x"], ret := .int .i64 }
  pre := fun ⟨x, _⟩ => 0 ≤ x
  post := fun ⟨x, _⟩ _ r => r = x * x

example : PrimTag.sym [sqS] (.ext 0) [.int .i64 x] (st₀ r xs) =
    .obl .pre "sq" (0 ≤ x)
      (.all "res" (.int .i64) fun y => .hyp (y = x * x) (.ok (.int .i64 y) (bump (st₀ r xs)))) :=
  rfl

example : PrimTag.sym [] (.ext 0) [.int .i64 x] st = .stuck := rfl

example : sym (.strLength) [.big 1] st = .stuck := rfl

end PrimsTest
