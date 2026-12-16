/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Attr
import Vjl.Model.Float64

namespace Vjl

inductive IntTy where
  | i8 | i16 | i32 | i64 | i128 | u8 | u16 | u32 | u64 | u128
  deriving DecidableEq, Repr

namespace IntTy

@[implicit_reducible] def bits : IntTy → Nat
  | i8 | u8 => 8 | i16 | u16 => 16 | i32 | u32 => 32 | i64 | u64 => 64 | i128 | u128 => 128

def signed : IntTy → Bool
  | i8 | i16 | i32 | i64 | i128 => true
  | _ => false

def min (t : IntTy) : Int := if t.signed then -(2 ^ (t.bits - 1)) else 0

def max (t : IntTy) : Int := if t.signed then 2 ^ (t.bits - 1) - 1 else 2 ^ t.bits - 1

def InRange (t : IntTy) (x : Int) : Prop := t.min ≤ x ∧ x ≤ t.max

instance (t : IntTy) (x : Int) : Decidable (t.InRange x) := by unfold InRange; infer_instance

def wrap (t : IntTy) (x : Int) : Int := (x - t.min) % 2 ^ t.bits + t.min

end IntTy

abbrev Str := List UInt8

inductive Value where
  | nothing
  | bool (b : Bool)
  | int (t : IntTy) (v : Int)

  | big (v : Int)

  | float (f : Binary64)
  | str (s : Str)
  | tuple (vs : List Value)

  | struct (tag : Nat) (fields : List Value)

  | ref (r : Nat)

  | sym (tag : Nat)
  deriving Repr, Inhabited

namespace Logic

inductive Ty where
  | int (t : IntTy)
  | big
  | bool
  | float
  | str
  | nothing
  | sym (tag : Nat)
  | raw
  | tagged (identity repr : Ty)
  | tuple (fs : List Ty)
  | struct (tag : Nat) (fs : List Ty)
  | vec (e : Ty)
  | vecvec (e : Ty)
  | list (e : Ty)
  | mstruct (tag : Nat) (fs : List Ty)
  deriving Repr

abbrev Ty.element (nominal : Nat) (repr : Ty) : Ty := .tagged (.sym nominal) repr

abbrev Ty.vectorRef (element : Ty) : Ty := .tagged (.vec element) .raw

def IntTy.beqL : IntTy → IntTy → Bool
  | .i8, .i8 | .i16, .i16 | .i32, .i32 | .i64, .i64 | .i128, .i128 => true
  | .u8, .u8 | .u16, .u16 | .u32, .u32 | .u64, .u64 | .u128, .u128 => true
  | _, _ => false

mutual
def Ty.beq : Ty → Ty → Bool
  | .tagged g a, .tagged h b => Ty.beq g h && Ty.beq a b
  | .int a, .int b => IntTy.beqL a b
  | .big, .big | .bool, .bool | .float, .float | .str, .str | .nothing, .nothing | .raw, .raw => true
  | .sym a, .sym b => Nat.beq a b
  | .tuple as, .tuple bs => Ty.beqs as bs
  | .struct a as, .struct b bs => Nat.beq a b && Ty.beqs as bs
  | .vec a, .vec b => Ty.beq a b
  | .vecvec a, .vecvec b => Ty.beq a b
  | .list a, .list b => Ty.beq a b
  | .mstruct a as, .mstruct b bs => Nat.beq a b && Ty.beqs as bs
  | _, _ => false

def Ty.beqs : List Ty → List Ty → Bool
  | [], [] => true
  | a :: as, b :: bs => Ty.beq a b && Ty.beqs as bs
  | _, _ => false
end

end Logic

inductive Obj where

  | vec (elems : List Value) (element : Logic.Ty := .raw)

  | mut (tag : Nat) (fields : List Value)
  deriving Repr, Inhabited

abbrev Heap := List Obj

abbrev Prim := List Value → Heap → Option (Value × Heap)

inductive PrimResult where
  | ok (value : Value) (heap : Heap)
  | exc (kind : String) (heap : Heap)
  | unsupported
  deriving Repr

def PrimResult.success? : PrimResult → Option (Value × Heap)
  | .ok v h => some (v, h)
  | _ => none

abbrev External := List Value → Heap → PrimResult

abbrev Oracle := List Bool → Bool

abbrev Library := Oracle → External

inductive TypeTest where
  | nothing | bool | int (t : IntTy) | big | float | str
  | tuple (n : Nat)
  | struct (tag : Nat)

  | mut (tag : Nat)

  | vec (element : Logic.Ty)

  | sym (tag : Nat)
  deriving Repr

inductive Junk where
  | int (t : IntTy)
  | bool
  | float
  | tuple (fields : List Junk)
  | struct (tag : Nat) (fields : List Junk)
  | offset (bytes : Nat) (field : Junk)
  | element (nominal : Nat) (repr : Junk)
  deriving Repr

inductive BitOp where
  | and | or | xor | shl | lshr | ashr
  deriving Repr

inductive BitFn where
  | not | ones | trailing | leading
  deriving Repr


inductive DictOp where
  | empty | size | has | get | getDefault | put
  deriving Repr

inductive PrimTag where
  | dict (op : DictOp) (key value : IntTy)
  | bit2 (o : BitOp) (t : IntTy)
  | bit1 (o : BitFn) (t : IntTy)
  | id
  | guardDiv (t : IntTy)
  | guardFld (t : IntTy)
  | guardNonzero
  | guardToInt (t : IntTy)
  | guardIndex
  | guardNonempty
  | guardSqrt
  | add (t : IntTy)
  | sub (t : IntTy)
  | mul (t : IntTy)
  | min (t : IntTy)
  | max (t : IntTy)
  | abs (t : IntTy)
  | neg (t : IntTy)
  | div (t : IntTy)
  | rem (t : IntTy)
  | fld (t : IntTy)
  | mod (t : IntTy)
  | wrapTo (t : IntTy)
  | toInt (t : IntTy)
  | lt
  | le
  | eq
  | ne
  | swap (p : PrimTag)
  | bigAdd
  | bigSub
  | bigMul
  | bigNeg
  | bigDiv
  | bigRem
  | bigFld
  | bigMod
  | bigAbs
  | bigPow
  | toBig
  | bigShl
  | bigShr
  | not
  | and
  | or
  | boolEq
  | egal
  | tuple
  | field (i : Nat)
  | definedField (i : Nat)
  | indexedIterate (i : Nat)
  | struct (tag : Nat)
  | structOfTuple (tag : Nat)
  | isa (t : TypeTest)
  | assertType (t : TypeTest)
  | floatAdd
  | floatSub
  | floatMul
  | floatDiv
  | floatNeg
  | floatAbs
  | floatSqrt
  | floatLt
  | floatLe
  | floatEq
  | floatNe
  | floatIsNaN
  | floatIsFinite
  | floatIsEqual
  | floatOfInt
  | floatFromBits
  | floatDecompose
  | strEq
  | strConcat
  | strLength
  | newMutOfTuple (tag : Nat)
  | newMut (tag : Nat)
  | newMutJunk (tag : Nat) (omitted : List (Option Junk))
  | getMut (i : Nat)
  | isAssigned (i : Nat)
  | setMut (i : Nat)
  | unitRange (t : IntTy)
  | rangeFirst (t : IntTy)
  | rangeNext (t : IntTy)
  | rangeLength
  | oneTo
  | oneToFirst
  | oneToNext
  | vecEmpty (element : Logic.Ty := .raw)
  | vecEmptyVV (element : Logic.Ty)
  | vecUndef (element : Logic.Ty := .raw)
  | vecJunk (k : Junk)
  | vecFill (element : Logic.Ty := .raw)
  | vecLength
  | vecIsEmpty
  | vecIndices
  | vecOf (element : Logic.Ty := .raw)
  | vecGet
  | vecSet
  | vecPush (maxLength : Int)
  | vecPop
  | vecCopy
  | vecSlice
  | vecFirst
  | vecLast
  | vecSize
  | vecReverse
  | vecReverseInPlace
  | vecSort (t : IntTy)
  | vecClear
  | vecAppend (maxLength maxDelta : Int)
  | vecConcat
  | vecSum (t : IntTy)
  | vecBigSum
  | vecMaximum (t : IntTy)
  | vecMinimum (t : IntTy)
  | vecContains
  | vecEq
  | vecIter
  | ext (index : Nat)
  | checked (catchable : Bool) (cell : Option Nat) (p : PrimTag)
  deriving Repr

inductive Arg where
  | var (i : Nat)
  | const (v : Value)

inductive Rhs where
  | arg (a : Arg)
  | prim (p : PrimTag) (args : List Arg)

  | call (f : Nat) (args : List Arg)

inductive Stmt where
  | set (dst : Nat) (rhs : Rhs)
  | goto (target : Nat)

  | gotoIfNot (cond : Arg) (target : Nat)
  | ret (a : Arg)

  | cut (keep : List Bool)

  | throw (kind : String := "Exception")

  | rethrow (a : Arg) (kind : String := "Exception")

  | enter (handler : Nat)

  | leave (n : Nat)

  | fail

structure Fn where
  nvars : Nat
  code : List Stmt

structure Program where
  fns : List Fn
  externals : List Library := []
  exceptionCell : Option Nat := none

abbrev Env := List (Option Value)

namespace Env

def get (env : Env) (i : Nat) : Option Value := (env[i]?).join

def set (env : Env) (i : Nat) (v : Value) : Env := List.set env i (some v)

def arg (env : Env) : Arg → Option Value
  | .var i => env.get i
  | .const v => some v

def args (env : Env) : List Arg → Option (List Value)
  | [] => some []
  | a :: as =>
    match env.arg a, env.args as with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def restrict (keep : List Bool) (env : Env) : Env :=
  List.zipWith (fun k v => if k then v else none) keep env

def init (nvars : Nat) (args : List Value) : Env :=
  args.map some ++ List.replicate (nvars - args.length) none

end Env

namespace Program

def stmt (P : Program) (f pc : Nat) : Option Stmt :=
  match P.fns[f]? with
  | some fn => fn.code[pc]?
  | none => none

def entry (P : Program) (f : Nat) (args : List Value) : Env :=
  match P.fns[f]? with
  | some fn => Env.init fn.nvars args
  | none => []

end Program

end Vjl
