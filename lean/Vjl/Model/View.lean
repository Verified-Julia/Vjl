/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Spec
import Vjl.Model.Prim

namespace Vjl

structure View (α : Type) where
  enc : α → Value
  ok : α → Prop

structure Fields (α : Type) where
  encs : α → List Value
  ok : α → Prop

namespace Fields

def nil : Fields Unit := ⟨fun _ => [], fun _ => True⟩

def one (v : View α) : Fields α := ⟨fun x => [v.enc x], v.ok⟩

def cons (v : View α) (f : Fields β) : Fields (α × β) :=
  ⟨fun x => v.enc x.1 :: f.encs x.2, fun x => v.ok x.1 ∧ f.ok x.2⟩

end Fields

namespace View

def int (t : IntTy) : View Int := ⟨.int t, t.InRange⟩

def big : View Int := ⟨.big, fun _ => True⟩

def bool : View Bool := ⟨.bool, fun _ => True⟩

def float : View Binary64 := ⟨.float, fun _ => True⟩

def str : View Str := ⟨.str, fun _ => True⟩

def nothing : View Unit := ⟨fun _ => .nothing, fun _ => True⟩

def const (v : Value) : View Unit := ⟨fun _ => v, fun _ => True⟩
def list (v : View α) : View (List α) :=
  ⟨fun xs => .tuple (xs.map v.enc), fun xs => (∀ x ∈ xs, v.ok x) ∧ IntTy.i64.InRange xs.length⟩
def raw : View Value := ⟨id, fun _ => True⟩

def tuple (f : Fields α) : View α := ⟨fun x => .tuple (f.encs x), f.ok⟩

def struct (tag : Nat) (f : Fields α) : View α := ⟨fun x => .struct tag (f.encs x), f.ok⟩

end View

def IsVec (h : Heap) (r : Nat) (enc : α → Value) (ok : α → Prop) (xs : List α)
    (element : Logic.Ty := .raw) : Prop :=
  h[r]? = some (.vec (xs.map enc) element) ∧ (∀ x ∈ xs, ok x) ∧ IntTy.i64.InRange xs.length

def IsMut (h : Heap) (r : Nat) (tag : Nat) (f : Fields α) (x : α) : Prop :=
  h[r]? = some (.mut tag (f.encs x)) ∧ f.ok x

def IsVecVec (h : Heap) (r : Nat) (refs : List Nat) (enc : α → Value) (ok : α → Prop)
    (xss : List (List α)) (element : Logic.Ty := .raw) : Prop :=
  h[r]? = some (.vec (refs.map Value.ref) (.vectorRef element)) ∧ refs.length = xss.length ∧
    IntTy.i64.InRange xss.length ∧
    ∀ k, k < xss.length → IsVec h (refs.getD k 0) enc ok (xss.getD k []) element

def Frame (h h' : Heap) (mods : List Nat) : Prop :=
  h.length ≤ h'.length ∧ ∀ r, r < h.length → r ∉ mods → h'[r]? = h[r]?

def idx [Inhabited α] (xs : List α) (i : Int) : α := xs.getD (i - 1).toNat default

notation:max xs "⟦" i "⟧" => idx xs i

structure MatrixValue (α : Type) where
  rows : Int
  cols : Int
  cells : List α
  deriving Inhabited, DecidableEq

def MatrixValue.dimension (a : MatrixValue α) (d : Int) : Int :=
  if d = 1 then a.rows else if d = 2 then a.cols else 1

def MatrixValue.get [Inhabited α] (a : MatrixValue α) (i j : Int) : α :=
  a.cells⟦i + (j - 1) * a.rows⟧

def matrixDescriptor (header backing : Nat) (offset rows cols : Int) : Value :=
  .struct 6 [.ref header, .ref backing, .int .i64 offset, .int .i64 rows, .int .i64 cols]

def IsMatrix (h : Heap) (header backing : Nat) (offset : Int) (v : View α) (a : MatrixValue α)
    (element : Logic.Ty := .raw) : Prop :=
  h[header]? = some (.mut 7 []) ∧ 0 ≤ a.rows ∧ a.rows < IntTy.i64.max ∧
  0 ≤ a.cols ∧ a.cols < IntTy.i64.max ∧ (a.cells.length : Int) = a.rows * a.cols ∧
  0 ≤ offset ∧ IntTy.i64.InRange (offset + a.cells.length) ∧ (∀ x ∈ a.cells, v.ok x) ∧
  ∃ es, h[backing]? = some (.vec es element) ∧ offset + a.cells.length ≤ (es.length : Int) ∧
    (es.drop offset.toNat).take a.cells.length = a.cells.map v.enc

def MatrixFrame (before after : Heap) (backing : Nat) (offset count : Int) : Prop :=
  ∃ es es' element, before[backing]? = some (.vec es element) ∧ after[backing]? = some (.vec es' element) ∧
    es.take offset.toNat = es'.take offset.toNat ∧
    es.drop (offset + count).toNat = es'.drop (offset + count).toNat

end Vjl
