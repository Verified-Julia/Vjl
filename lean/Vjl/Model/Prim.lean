/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.IntDict

namespace Vjl

def Tag.unitRange : Nat := 1
def Tag.oneTo : Nat := 3
def Tag.errorException : Nat := 2
def Tag.opaqueException : Nat := 5
def Tag.boundsError : Nat := 9
def Tag.divideError : Nat := 10
def Tag.keyError : Nat := 11
def Tag.inexactError : Nat := 12
def Tag.domainError : Nat := 13
def Tag.argumentError : Nat := 14
def Tag.undefRefError : Nat := 15

def Value.undef : Value := .sym 0

def Value.toInt? : Value → Option Int
  | .int _ v => some v
  | .big v => some v
  | _ => none

def Value.egal? : Value → Value → Option Bool
  | .nothing, .nothing => some true
  | .bool a, .bool b => some (a == b)
  | .int s a, .int t b => some (s == t && a == b)
  | .ref a, .ref b => some (a == b)
  | .sym a, .sym b => some (a == b)
  | .float a, .float b => if a.isNaN || b.isNaN then none else some (a.toBits == b.toBits)
  | .str a, .str b => some (a == b)
  | .big _, .big _ => none
  | .tuple _, .tuple _ | .struct _ _, .struct _ _ => none
  | _, _ => some false

def TypeTest.holds : TypeTest → Value → Heap → Bool
  | .nothing, .nothing, _ | .bool, .bool _, _ | .big, .big _, _ | .float, .float _, _
  | .str, .str _, _ => true
  | .int t, .int s _, _ => t == s
  | .tuple n, .tuple vs, _ => vs.length == n
  | .struct tag, .struct tag' _, _ => tag == tag'
  | .sym tag, .sym tag', _ => tag == tag'
  | .mut tag, .ref r, h =>
    match h[r]? with
    | some (.mut tag' _) => tag == tag'
    | _ => false
  | .vec e, .ref r, h =>
    match h[r]? with
    | some (.vec _ e') => Logic.Ty.beq e' e
    | _ => false
  | _, _, _ => false

def assigned : Option Value → Option Value
  | some (.sym 0) => none
  | v => v

def vget (es : List Value) (i : Int) : Option Value :=
  if 1 ≤ i ∧ i ≤ es.length then assigned es[(i - 1).toNat]? else none

def allAssigned (es : List Value) : Bool := es.all fun v => (assigned (some v)).isSome

def withHeap (h : Heap) : Option Value → Option (Value × Heap)
  | some v => some (v, h)
  | none => none

def strTail (b : UInt8) : Nat :=
  if b < 0xc0 then 0 else if b < 0xe0 then 1 else if b < 0xf0 then 2 else if b < 0xf8 then 3 else 0

def strChars : Nat → Str → Nat
  | _, [] => 0
  | 0, b :: bs => 1 + strChars (strTail b) bs
  | k + 1, b :: bs => if 0x80 ≤ b ∧ b < 0xc0 then strChars k bs else 1 + strChars (strTail b) bs

opaque junk : Nat → Nat → Int

mutual
def Junk.bits : Junk → Nat → Option Value
  | .int t, u => some (.int t (t.wrap u))
  | .bool, u => if u % 256 = 0 then some (.bool false) else if u % 256 = 1 then some (.bool true) else none
  | .float, u => some (.float (Binary64.ofBits u.toUInt64))
  | .tuple ks, u => (Junk.bitsList ks u).map .tuple
  | .struct g ks, u => (Junk.bitsList ks u).map (.struct g)
  | .offset o k, u => k.bits (u / 2 ^ (8 * o))
  | .element _ k, u => k.bits u

def Junk.bitsList : List Junk → Nat → Option (List Value)
  | [], _ => some []
  | k :: ks, u => match k.bits u, Junk.bitsList ks u with
    | some v, some vs => some (v :: vs)
    | _, _ => none
end

def Junk.value : Junk → Int → Option Value
  | .int t, x => some (.int t (t.wrap x))
  | .bool, x => some (.bool (x % 2 == 0))
  | .float, x => some (.float (Binary64.ofBits x.toNat.toUInt64))
  | k, x => k.bits x.toNat

def Junk.cells (k : Junk) (a : Nat) : List Nat → Option (List Value)
  | [] => some []
  | i :: is => match k.value (junk a i), Junk.cells k a is with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def Junk.omitted (a : Nat) : Nat → List (Option Junk) → Option (List Value)
  | _, [] => some []
  | j, none :: ks => (Junk.omitted a (j + 1) ks).map (Value.undef :: ·)
  | j, some k :: ks => match k.value (junk a j), Junk.omitted a (j + 1) ks with
    | some v, some vs => some (v :: vs)
    | _, _ => none

def unsignedOf (t : IntTy) (a : Int) : Nat := (a % 2 ^ t.bits).toNat

def onesIn : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => u % 2 + onesIn k (u / 2)

def trailingIn : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => if u % 2 = 1 then 0 else 1 + trailingIn k (u / 2)

def lengthIn : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, u => if u = 0 then 0 else 1 + lengthIn k (u / 2)

def BitOp.apply (t : IntTy) : BitOp → Int → Int → Int
  | .and, a, b => ((unsignedOf t a &&& unsignedOf t b : Nat) : Int)
  | .or, a, b => ((unsignedOf t a ||| unsignedOf t b : Nat) : Int)
  | .xor, a, b => ((unsignedOf t a ^^^ unsignedOf t b : Nat) : Int)
  | .shl, a, n => if 0 ≤ n ∧ n < t.bits then a * 2 ^ n.toNat else 0
  | .lshr, a, n => if 0 ≤ n ∧ n < t.bits then ((unsignedOf t a / 2 ^ n.toNat : Nat) : Int) else 0
  | .ashr, a, n => if 0 ≤ n ∧ n < t.bits then a / 2 ^ n.toNat else if a < 0 then -1 else 0

def BitFn.apply (t : IntTy) : BitFn → Int → Int
  | .not, a => -a - 1
  | .ones, a => (onesIn t.bits (unsignedOf t a) : Nat)
  | .trailing, a => (trailingIn t.bits (unsignedOf t a) : Nat)
  | .leading, a => (t.bits - lengthIn t.bits (unsignedOf t a) : Nat)

mutual
def Junk.ty : Junk → Logic.Ty
  | .int t => .int t
  | .bool => .bool
  | .float => .float
  | .tuple ks => .tuple (Junk.tys ks)
  | .struct g ks => .struct g (Junk.tys ks)
  | .offset _ k => k.ty
  | .element n k => .tagged (.sym n) k.ty

def Junk.tys : List Junk → List Logic.Ty
  | [] => []
  | k :: ks => k.ty :: Junk.tys ks
end

namespace Prim

def dict (op : DictOp) (k v : IntTy) : Prim := fun args h => withHeap h (IntDict.apply op k v args)

def bit2 (o : BitOp) (t : IntTy) : Prim
  | [.int _ a, .int u b], h =>
    if (unsignedOf u b < t.bits ↔ unsignedOf u b % 2 ^ t.bits < t.bits) then
      some (.int t (t.wrap (o.apply t a b)), h)
    else none
  | _, _ => none

def bit1 (o : BitFn) (t : IntTy) : Prim
  | [.int _ a], h => some (.int t (t.wrap (o.apply t a)), h)
  | _, _ => none

def id : Prim
  | [v], h => some (v, h)
  | _, _ => none

def guardDiv (t : IntTy) : Prim
  | [.int _ a, .int _ b], h => some (.bool (decide (b ≠ 0 ∧ t.InRange (a.tdiv b))), h)
  | _, _ => none

def guardFld (t : IntTy) : Prim
  | [.int _ a, .int _ b], h => some (.bool (decide (b ≠ 0 ∧ t.InRange (a.fdiv b))), h)
  | _, _ => none

def guardNonzero : Prim
  | [_, .int _ b], h | [_, .big b], h => some (.bool (decide (b ≠ 0)), h)
  | _, _ => none

def guardToInt (t : IntTy) : Prim
  | [.int _ a], h | [.big a], h => some (.bool (decide (t.InRange a)), h)
  | _, _ => none

abbrev sliceInBounds (a b : Int) (n : Nat) : Prop := b < a ∨ (1 ≤ a ∧ b ≤ n)

def guardIndex : Prim
  | [.ref r, .int _ i], h | [.ref r, _, .int _ i], h =>
    match h[r]? with
    | some (.vec es _) => some (.bool (decide (1 ≤ i ∧ i ≤ es.length)), h)
    | _ => none
  | [.ref r, .struct _ [.int _ a, .int _ b]], h =>
    match h[r]? with
    | some (.vec es _) => some (.bool (decide (sliceInBounds a b es.length)), h)
    | _ => none
  | _, _ => none

def guardNonempty : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) => some (.bool (es.length != 0), h)
    | _ => none
  | _, _ => none

def guardSqrt : Prim
  | [.float a], h => some (.bool (!(a.less (.zero false))), h)
  | _, _ => none

def add (t : IntTy) : Prim
  | [.int _ a, .int _ b], h => some (.int t (t.wrap (a + b)), h)
  | _, _ => none

def sub (t : IntTy) : Prim
  | [.int _ a, .int _ b], h => some (.int t (t.wrap (a - b)), h)
  | _, _ => none

def mul (t : IntTy) : Prim
  | [.int _ a, .int _ b], h => some (.int t (t.wrap (a * b)), h)
  | _, _ => none

def min (t : IntTy) : Prim
  | [.int _ a, .int _ b], h => some (.int t (if b < a then b else a), h)
  | _, _ => none

def max (t : IntTy) : Prim
  | [.int _ a, .int _ b], h => some (.int t (if a < b then b else a), h)
  | _, _ => none

def abs (t : IntTy) : Prim
  | [.int _ a], h => some (.int t (t.wrap (if a < 0 then -a else a)), h)
  | _, _ => none

def neg (t : IntTy) : Prim
  | [.int _ a], h => some (.int t (t.wrap (-a)), h)
  | _, _ => none

def div (t : IntTy) : Prim
  | [.int _ a, .int _ b], h =>
    if b ≠ 0 ∧ t.InRange (a.tdiv b) then some (.int t (a.tdiv b), h) else none
  | _, _ => none

def rem (t : IntTy) : Prim
  | [.int _ a, .int _ b], h => if b ≠ 0 then some (.int t (a.tmod b), h) else none
  | _, _ => none

def fld (t : IntTy) : Prim
  | [.int _ a, .int _ b], h =>
    if b ≠ 0 ∧ t.InRange (a.fdiv b) then some (.int t (a.fdiv b), h) else none
  | _, _ => none

def mod (t : IntTy) : Prim
  | [.int _ a, .int _ b], h => if b ≠ 0 then some (.int t (a.fmod b), h) else none
  | _, _ => none

def wrapTo (t : IntTy) : Prim
  | [.int _ a], h => some (.int t (t.wrap a), h)
  | _, _ => none

def toInt (t : IntTy) : Prim
  | [.int _ a], h | [.big a], h => if t.InRange a then some (.int t a, h) else none
  | _, _ => none

def lt : Prim
  | [.int _ a, .int _ b], h | [.int _ a, .big b], h | [.big a, .int _ b], h
  | [.big a, .big b], h => some (.bool (decide (a < b)), h)
  | _, _ => none

def le : Prim
  | [.int _ a, .int _ b], h | [.int _ a, .big b], h | [.big a, .int _ b], h
  | [.big a, .big b], h => some (.bool (decide (a ≤ b)), h)
  | _, _ => none

def eq : Prim
  | [.int _ a, .int _ b], h | [.int _ a, .big b], h | [.big a, .int _ b], h
  | [.big a, .big b], h => some (.bool (decide (a = b)), h)
  | _, _ => none

def ne : Prim
  | [.int _ a, .int _ b], h | [.int _ a, .big b], h | [.big a, .int _ b], h
  | [.big a, .big b], h => some (.bool (decide (a ≠ b)), h)
  | _, _ => none

def swap (p : Prim) : Prim
  | [a, b], h => p [b, a] h
  | _, _ => none

def bigAdd : Prim
  | [.int _ a, .big b], h | [.big a, .int _ b], h | [.big a, .big b], h => some (.big (a + b), h)
  | _, _ => none

def bigSub : Prim
  | [.int _ a, .big b], h | [.big a, .int _ b], h | [.big a, .big b], h => some (.big (a - b), h)
  | _, _ => none

def bigMul : Prim
  | [.int _ a, .big b], h | [.big a, .int _ b], h | [.big a, .big b], h => some (.big (a * b), h)
  | _, _ => none

def bigNeg : Prim
  | [.big a], h => some (.big (-a), h)
  | _, _ => none

def bigDiv : Prim
  | [.int _ a, .big b], h | [.big a, .int _ b], h | [.big a, .big b], h =>
    if b ≠ 0 then some (.big (a.tdiv b), h) else none
  | _, _ => none

def bigRem : Prim
  | [.int _ a, .big b], h | [.big a, .int _ b], h | [.big a, .big b], h =>
    if b ≠ 0 then some (.big (a.tmod b), h) else none
  | _, _ => none

def bigFld : Prim
  | [.int _ a, .big b], h | [.big a, .int _ b], h | [.big a, .big b], h =>
    if b ≠ 0 then some (.big (a.fdiv b), h) else none
  | _, _ => none

def bigMod : Prim
  | [.int _ a, .big b], h | [.big a, .int _ b], h | [.big a, .big b], h =>
    if b ≠ 0 then some (.big (a.fmod b), h) else none
  | _, _ => none

def bigAbs : Prim
  | [.big a], h => some (.big (if a < 0 then -a else a), h)
  | _, _ => none

def bigPow : Prim
  | [.big a, .int _ n], h =>
    if 0 ≤ n then some (.big (a ^ n.toNat), h)
    else if a = 1 then some (.big 1, h)
    else if a = -1 then some (.big (if n % 2 = 0 then 1 else -1), h)
    else none
  | _, _ => none

def toBig : Prim
  | [.int _ a], h | [.big a], h => some (.big a, h)
  | _, _ => none

def bigShl : Prim
  | [.big a, .int _ n], h => if 0 ≤ n then some (.big (a * 2 ^ n.toNat), h) else none
  | _, _ => none

def bigShr : Prim
  | [.big a, .int _ n], h => if 0 ≤ n then some (.big (a / 2 ^ n.toNat), h) else none
  | _, _ => none

def not : Prim
  | [.bool a], h => some (.bool (!a), h)
  | _, _ => none

def and : Prim
  | [.bool a, .bool b], h => some (.bool (a && b), h)
  | _, _ => none

def or : Prim
  | [.bool a, .bool b], h => some (.bool (a || b), h)
  | _, _ => none

def boolEq : Prim
  | [.bool a, .bool b], h => some (.bool (a == b), h)
  | _, _ => none

def egal : Prim
  | [a, b], h =>
    match a.egal? b with
    | some r => some (.bool r, h)
    | none => none
  | _, _ => none

def tuple : Prim := fun vs h => some (.tuple vs, h)

def field (i : Nat) : Prim
  | [.tuple vs], h | [.struct _ vs], h =>
    match vs[i - 1]? with
    | some v => some (v, h)
    | none => none
  | _, _ => none

def definedField (i : Nat) : Prim
  | [.struct _ vs], h =>
    match vs[i - 1]? with
    | some (.sym 0) => none
    | some v => some (v, h)
    | none => none
  | _, _ => none

def indexedIterate (i : Nat) : Prim
  | [.tuple vs], h =>
    match vs[i - 1]? with
    | some v => some (.tuple [v, .int .i64 (i + 1)], h)
    | none => none
  | _, _ => none

def struct (tag : Nat) : Prim := fun vs h => some (.struct tag vs, h)

def structOfTuple (tag : Nat) : Prim
  | [.tuple vs], h => some (.struct tag vs, h)
  | _, _ => none

def isa (t : TypeTest) : Prim
  | [v], h => some (.bool (t.holds v h), h)
  | _, _ => none

def assertType (t : TypeTest) : Prim
  | [v], h => if t.holds v h then some (v, h) else none
  | _, _ => none

def floatAdd : Prim
  | [.float a, .float b], h => some (.float (a.add b), h)
  | _, _ => none

def floatSub : Prim
  | [.float a, .float b], h => some (.float (a.sub b), h)
  | _, _ => none

def floatMul : Prim
  | [.float a, .float b], h => some (.float (a.mul b), h)
  | _, _ => none

def floatDiv : Prim
  | [.float a, .float b], h => some (.float (a.div b), h)
  | _, _ => none

def floatNeg : Prim
  | [.float a], h => some (.float a.neg, h)
  | _, _ => none

def floatAbs : Prim
  | [.float a], h => some (.float a.abs, h)
  | _, _ => none

def floatSqrt : Prim
  | [.float a], h => if a.less (.zero false) then none else some (.float a.sqrt, h)
  | _, _ => none

def floatLt : Prim
  | [.float a, .float b], h => some (.bool (a.less b), h)
  | _, _ => none

def floatLe : Prim
  | [.float a, .float b], h => some (.bool (a.lessEqual b), h)
  | _, _ => none

def floatEq : Prim
  | [.float a, .float b], h => some (.bool (a.eqIEEE b), h)
  | _, _ => none

def floatNe : Prim
  | [.float a, .float b], h => some (.bool (!(a.eqIEEE b)), h)
  | _, _ => none

def floatIsNaN : Prim
  | [.float a], h => some (.bool a.isNaN, h)
  | _, _ => none

def floatIsFinite : Prim
  | [.float a], h => some (.bool a.isFinite, h)
  | _, _ => none

def floatIsEqual : Prim
  | [.float a, .float b], h => some (.bool (a.isequal b), h)
  | _, _ => none

def intToFloat (make : Int → Binary64) : Prim
  | [.int _ n], h => some (.float (make n), h)
  | _, _ => none

abbrev floatOfInt := intToFloat Binary64.ofInt
abbrev floatFromBits := intToFloat (fun n => .ofBits n.toNat.toUInt64)

def floatDecompose : Prim
  | [.float a], h =>
    let (m, e, s) := a.decompose
    some (.tuple [.int .i64 m, .int .i64 e, .int .i64 s], h)
  | _, _ => none

def strEq : Prim
  | [.str a, .str b], h => some (.bool (a == b), h)
  | _, _ => none

def strConcat : Prim := fun vs h =>
  let rec go : List Value → Option Str
    | [] => some []
    | .str a :: rest => (go rest).map (a ++ ·)
    | _ => none
  (go vs).map (.str ·, h)

def strLength : Prim
  | [.str a], h => some (.int .i64 (strChars 0 a), h)
  | _, _ => none

def newMutOfTuple (tag : Nat) : Prim
  | [.tuple vs], h => some (.ref h.length, h ++ [.mut tag vs])
  | _, _ => none

def newMut (tag : Nat) : Prim := fun vs h => some (.ref h.length, h ++ [.mut tag vs])

def newMutJunk (tag : Nat) (omitted : List (Option Junk)) : Prim := fun vs h =>
  (Junk.omitted h.length vs.length omitted).map fun ws => (.ref h.length, h ++ [.mut tag (vs ++ ws)])

def getMut (i : Nat) : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.mut _ vs) =>
      match vs[i - 1]? with
      | some (.sym 0) => none
      | some v => some (v, h)
      | none => none
    | _ => none
  | _, _ => none

def isAssigned (i : Nat) : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.mut _ vs) =>
      match vs[i - 1]? with
      | some (.sym 0) => some (.bool false, h)
      | some _ => some (.bool true, h)
      | none => none
    | _ => none
  | _, _ => none

def setMut (i : Nat) : Prim
  | [.ref r, v], h =>
    match h[r]? with
    | some (.mut tag vs) =>
      if i - 1 < vs.length then some (v, h.set r (.mut tag (vs.set (i - 1) v))) else none
    | _ => none
  | _, _ => none

def unitRange (t : IntTy) : Prim
  | [.int _ a, .int _ b], h =>
    some (.struct Tag.unitRange [.int t a, .int t (if a ≤ b then b else t.wrap (a - 1))], h)
  | _, _ => none

def rangeFirst (t : IntTy) : Prim
  | [.struct _ [.int _ a, .int _ b]], h =>
    some (if b < a then .nothing else .tuple [.int t a, .int t a], h)
  | _, _ => none

def rangeNext (t : IntTy) : Prim
  | [.struct _ [_, .int _ b], .int _ i], h =>
    some (if i = b then .nothing
      else .tuple [.int t (t.wrap (i + 1)), .int t (t.wrap (i + 1))], h)
  | _, _ => none

def rangeLength : Prim
  | [.struct _ [.int _ a, .int _ b]], h => some (.int .i64 (IntTy.i64.wrap (b - a + 1)), h)
  | _, _ => none

def oneTo : Prim
  | [.int _ n], h => some (.struct Tag.oneTo [.int .i64 (if 0 ≤ n then n else 0)], h)
  | _, _ => none

def oneToFirst : Prim
  | [.struct _ [.int _ b]], h =>
    some (if b < 1 then .nothing else .tuple [.int .i64 1, .int .i64 1], h)
  | _, _ => none

def oneToNext : Prim
  | [.struct _ [.int _ b], .int _ i], h =>
    some (if i = b then .nothing
      else .tuple [.int .i64 (IntTy.i64.wrap (i + 1)), .int .i64 (IntTy.i64.wrap (i + 1))], h)
  | _, _ => none

def vecEmpty (e : Logic.Ty) : Prim
  | [], h => some (.ref h.length, h ++ [.vec [] e])
  | _, _ => none

def vecUndef (e : Logic.Ty) : Prim
  | [.int _ n], h =>
    if 0 ≤ n then some (.ref h.length, h ++ [.vec (List.replicate n.toNat Value.undef) e]) else none
  | _, _ => none

def vecJunk (k : Junk) : Prim
  | [.int _ n], h =>
    if 0 ≤ n
    then (k.cells h.length (List.range n.toNat)).map fun es => (.ref h.length, h ++ [.vec es k.ty])
    else none
  | _, _ => none

def vecFill (e : Logic.Ty) : Prim
  | [x, .int _ n], h =>
    if 0 ≤ n then some (.ref h.length, h ++ [.vec (List.replicate n.toNat x) e]) else none
  | _, _ => none

def vecLength : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) => some (.int .i64 es.length, h)
    | _ => none
  | _, _ => none

def vecIsEmpty : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) => some (.bool (es.length == 0), h)
    | _ => none
  | _, _ => none

def vecIndices : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) => some (.struct Tag.oneTo [.int .i64 es.length], h)
    | _ => none
  | _, _ => none

def vecOf (e : Logic.Ty) : Prim := fun vs h =>
  if (vs.length : Int) ≤ IntTy.i64.max then some (.ref h.length, h ++ [.vec vs e]) else none

def vecGet : Prim
  | [.ref r, .int _ i], h =>
    match h[r]? with
    | some (.vec es _) => withHeap h (vget es i)
    | _ => none
  | _, _ => none

def vecSet : Prim
  | [.ref r, x, .int _ i], h =>
    match h[r]? with
    | some (.vec es element) =>
      if 1 ≤ i ∧ i ≤ es.length then some (.ref r, h.set r (.vec (es.set (i - 1).toNat x) element)) else none
    | _ => none
  | _, _ => none

def vecPush (maxLength : Int) : Prim
  | [.ref r, x], h =>
    match h[r]? with
    | some (.vec es element) =>
      if (es.length : Int) < Min.min maxLength IntTy.i64.max then some (.ref r, h.set r (.vec (es ++ [x]) element)) else none
    | _ => none
  | _, _ => none

def vecPop : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es element) =>
      match assigned es.getLast? with
      | some x => some (x, h.set r (.vec es.dropLast element))
      | none => none
    | _ => none
  | _, _ => none

def vecCopy : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es element) => some (.ref h.length, h ++ [.vec es element])
    | _ => none
  | _, _ => none

def vecSlice : Prim
  | [.ref r, .struct _ [.int _ a, .int _ b]], h =>
    match h[r]? with
    | some (.vec es element) =>
      if sliceInBounds a b es.length
      then some (.ref h.length, h ++ [.vec ((es.drop (a - 1).toNat).take (b - a + 1).toNat) element])
      else none
    | _ => none
  | _, _ => none

def vecFirst : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) => withHeap h (assigned es.head?)
    | _ => none
  | _, _ => none

def vecLast : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) => withHeap h (assigned es.getLast?)
    | _ => none
  | _, _ => none

def vecSize : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) => some (.tuple [.int .i64 es.length], h)
    | _ => none
  | _, _ => none

def vecReverse : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es element) => if allAssigned es then some (.ref h.length, h ++ [.vec es.reverse element]) else none
    | _ => none
  | _, _ => none

def reversePairs (es : List Value) (i : Nat) : Nat → Bool × List Value
  | 0 => (true, es)
  | n + 1 =>
    let j := es.length - 1 - i
    match assigned es[i]?, assigned es[j]? with
    | some a, some b => reversePairs ((es.set i b).set j a) (i + 1) n
    | _, _ => (false, es)

def vecReverseInPlace : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es element) =>
      let (ok, changed) := reversePairs es 0 (es.length / 2)
      if ok then some (.ref r, h.set r (.vec changed element)) else none
    | _ => none
  | _, _ => none

def vecClear : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec _ element) => some (.ref r, h.set r (.vec [] element))
    | _ => none
  | _, _ => none

def fixedInts (t : IntTy) : List Value → Option (List Int)
  | [] => some []
  | .int u x :: xs => if u = t then (fixedInts t xs).map (x :: ·) else none
  | _ => none

def vecSort (t : IntTy) : Prim
  | [.ref r], h => do
    let .vec es element ← h[r]? | none
    let xs ← fixedInts t es
    return (.ref r, h.set r (.vec (xs.mergeSort.map (Value.int t)) element))
  | _, _ => none

@[vjl_simp] def appendFits (maxLength maxDelta : Int) (old added : Nat) : Prop :=
  added = 0 ∨ (added : Int) ≤ maxDelta ∧ ((old + added : Nat) : Int) ≤ Min.min maxLength IntTy.i64.max

instance (maxLength maxDelta : Int) (old added : Nat) : Decidable (appendFits maxLength maxDelta old added) := by
  unfold appendFits
  infer_instance

def vecAppend (maxLength maxDelta : Int) : Prim
  | [.ref r, .ref q], h =>
    match h[r]? , h[q]? with
    | some (.vec es element), some (.vec fs _) =>
      if appendFits maxLength maxDelta es.length fs.length
      then some (.ref r, h.set r (.vec (es ++ fs) element)) else none
    | _, _ => none
  | _, _ => none

def vecConcat : Prim
  | [.ref r, .ref q], h =>
    match h[r]? , h[q]? with
    | some (.vec es element), some (.vec fs _) =>
      if ((es.length + fs.length : Nat) : Int) ≤ IntTy.i64.max
      then some (.ref h.length, h ++ [.vec (es ++ fs) element]) else none
    | _, _ => none
  | _, _ => none

def intsOf : List Value → Option (List Int)
  | [] => some []
  | v :: vs =>
    match v.toInt?, intsOf vs with
    | some x, some xs => some (x :: xs)
    | _, _ => none

def vecSum (t : IntTy) : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) =>
      match intsOf es with
      | some xs => some (.int t (xs.foldl (fun acc x => t.wrap (acc + x)) 0), h)
      | none => none
    | _ => none
  | _, _ => none

def vecBigSum : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) =>
      match intsOf es with
      | some xs => some (.big (xs.foldl (· + ·) 0), h)
      | none => none
    | _ => none
  | _, _ => none

def vecMaximum (t : IntTy) : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) =>
      match intsOf es with
      | some (x :: xs) => some (.int t (xs.foldl (fun a b => if a < b then b else a) x), h)
      | _ => none
    | _ => none
  | _, _ => none

def vecMinimum (t : IntTy) : Prim
  | [.ref r], h =>
    match h[r]? with
    | some (.vec es _) =>
      match intsOf es with
      | some (x :: xs) => some (.int t (xs.foldl (fun a b => if b < a then b else a) x), h)
      | _ => none
    | _ => none
  | _, _ => none

def vecContains : Prim
  | [x, .ref r], h =>
    match h[r]?, x.toInt? with
    | some (.vec es _), some y =>
      match intsOf es with
      | some xs => some (.bool (xs.contains y), h)
      | none => none
    | _, _ => none
  | _, _ => none

def vecEq : Prim
  | [.ref r, .ref q], h =>
    match h[r]?, h[q]? with
    | some (.vec es _), some (.vec fs _) =>
      match intsOf es, intsOf fs with
      | some xs, some ys => some (.bool (xs == ys), h)
      | _, _ => none
    | _, _ => none
  | _, _ => none

def vecIter : Prim
  | [.ref r, .int _ i], h =>
    match h[r]? with
    | some (.vec es _) =>
      if 1 ≤ i ∧ i ≤ es.length
      then withHeap h ((vget es i).map fun x => .tuple [x, .int .i64 (i + 1)])
      else some (.nothing, h)
    | _ => none
  | _, _ => none

end Prim

def Prim.fixed (t : IntTy) (p : Prim) : Prim := fun vs h =>
  if vs.all (fun | .int u _ => u == t | _ => false) then p vs h else none

def PrimTag.impl (ext : List External) : PrimTag → Prim
  | .dict op k v => Prim.dict op k v
  | .bit2 o t => Prim.bit2 o t
  | .bit1 o t => Prim.bit1 o t
  | .id => Prim.id
  | .guardDiv t => Prim.guardDiv t
  | .guardFld t => Prim.guardFld t
  | .guardNonzero => Prim.guardNonzero
  | .guardToInt t => Prim.guardToInt t
  | .guardIndex => Prim.guardIndex
  | .guardNonempty => Prim.guardNonempty
  | .guardSqrt => Prim.guardSqrt
  | .add t => Prim.fixed t (Prim.add t)
  | .sub t => Prim.fixed t (Prim.sub t)
  | .mul t => Prim.fixed t (Prim.mul t)
  | .min t => Prim.fixed t (Prim.min t)
  | .max t => Prim.fixed t (Prim.max t)
  | .abs t => Prim.fixed t (Prim.abs t)
  | .neg t => Prim.fixed t (Prim.neg t)
  | .div t => Prim.fixed t (Prim.div t)
  | .rem t => Prim.fixed t (Prim.rem t)
  | .fld t => Prim.fixed t (Prim.fld t)
  | .mod t => Prim.fixed t (Prim.mod t)
  | .wrapTo t => Prim.wrapTo t
  | .toInt t => Prim.toInt t
  | .lt => Prim.lt
  | .le => Prim.le
  | .eq => Prim.eq
  | .ne => Prim.ne
  | .swap p => Prim.swap (p.impl ext)
  | .bigAdd => Prim.bigAdd
  | .bigSub => Prim.bigSub
  | .bigMul => Prim.bigMul
  | .bigNeg => Prim.bigNeg
  | .bigDiv => Prim.bigDiv
  | .bigRem => Prim.bigRem
  | .bigFld => Prim.bigFld
  | .bigMod => Prim.bigMod
  | .bigAbs => Prim.bigAbs
  | .bigPow => Prim.bigPow
  | .toBig => Prim.toBig
  | .bigShl => Prim.bigShl
  | .bigShr => Prim.bigShr
  | .not => Prim.not
  | .and => Prim.and
  | .or => Prim.or
  | .boolEq => Prim.boolEq
  | .egal => Prim.egal
  | .tuple => Prim.tuple
  | .field i => if i = 0 then fun _ _ => none else Prim.field i
  | .definedField i => if i = 0 then fun _ _ => none else Prim.definedField i
  | .indexedIterate i => if i = 0 then fun _ _ => none else Prim.indexedIterate i
  | .struct tag => Prim.struct tag
  | .structOfTuple tag => Prim.structOfTuple tag
  | .isa t => Prim.isa t
  | .assertType t => Prim.assertType t
  | .floatAdd => Prim.floatAdd
  | .floatSub => Prim.floatSub
  | .floatMul => Prim.floatMul
  | .floatDiv => Prim.floatDiv
  | .floatNeg => Prim.floatNeg
  | .floatAbs => Prim.floatAbs
  | .floatSqrt => Prim.floatSqrt
  | .floatLt => Prim.floatLt
  | .floatLe => Prim.floatLe
  | .floatEq => Prim.floatEq
  | .floatNe => Prim.floatNe
  | .floatIsNaN => Prim.floatIsNaN
  | .floatIsFinite => Prim.floatIsFinite
  | .floatIsEqual => Prim.floatIsEqual
  | .floatOfInt => Prim.floatOfInt
  | .floatFromBits => Prim.floatFromBits
  | .floatDecompose => Prim.floatDecompose
  | .strEq => Prim.strEq
  | .strConcat => Prim.strConcat
  | .strLength => Prim.strLength
  | .newMutOfTuple tag => Prim.newMutOfTuple tag
  | .newMut tag => Prim.newMut tag
  | .newMutJunk tag omitted => Prim.newMutJunk tag omitted
  | .getMut i => if i = 0 then fun _ _ => none else Prim.getMut i
  | .isAssigned i => if i = 0 then fun _ _ => none else Prim.isAssigned i
  | .setMut i => if i = 0 then fun _ _ => none else Prim.setMut i
  | .unitRange t => Prim.unitRange t
  | .rangeFirst t => Prim.rangeFirst t
  | .rangeNext t => Prim.rangeNext t
  | .rangeLength => Prim.rangeLength
  | .oneTo => Prim.oneTo
  | .oneToFirst => Prim.oneToFirst
  | .oneToNext => Prim.oneToNext
  | .vecEmpty e => Prim.vecEmpty e
  | .vecEmptyVV e => Prim.vecEmpty (.vectorRef e)
  | .vecUndef e => Prim.vecUndef e
  | .vecJunk k => Prim.vecJunk k
  | .vecFill e => Prim.vecFill e
  | .vecLength => Prim.vecLength
  | .vecIsEmpty => Prim.vecIsEmpty
  | .vecIndices => Prim.vecIndices
  | .vecOf e => Prim.vecOf e
  | .vecGet => Prim.vecGet
  | .vecSet => Prim.vecSet
  | .vecPush limit => Prim.vecPush limit
  | .vecPop => Prim.vecPop
  | .vecCopy => Prim.vecCopy
  | .vecSlice => Prim.vecSlice
  | .vecFirst => Prim.vecFirst
  | .vecLast => Prim.vecLast
  | .vecSize => Prim.vecSize
  | .vecReverse => Prim.vecReverse
  | .vecReverseInPlace => Prim.vecReverseInPlace
  | .vecSort t => Prim.vecSort t
  | .vecClear => Prim.vecClear
  | .vecAppend limit delta => Prim.vecAppend limit delta
  | .vecConcat => Prim.vecConcat
  | .vecSum t => Prim.vecSum t
  | .vecBigSum => Prim.vecBigSum
  | .vecMaximum t => Prim.vecMaximum t
  | .vecMinimum t => Prim.vecMinimum t
  | .vecContains => Prim.vecContains
  | .vecEq => Prim.vecEq
  | .vecIter => Prim.vecIter
  | .ext k => fun vs h => (ext.getD k (fun _ _ => .unsupported) vs h).success?
  | .checked _ _ p => p.impl ext

def PrimTag.exceptionName : PrimTag → String
  | .dict .get _ _ => "KeyError"
  | .div _ | .fld _ | .rem _ | .mod _ | .bigDiv | .bigRem | .bigFld | .bigMod => "DivideError"
  | .toInt _ => "InexactError"
  | .assertType _ => "TypeError"
  | .floatSqrt | .bigPow => "DomainError"
  | .vecGet | .vecSet | .vecFirst | .vecLast | .vecSlice => "BoundsError"
  | .vecJunk _ | .vecUndef _ | .vecFill _ | .vecPop | .vecMaximum _ | .vecMinimum _ => "ArgumentError"
  | _ => "Exception"

def Exception.text (s : String) : Value := .str s.toUTF8.data.toList

def Exception.emptyArray : Value := Exception.text "array must be non-empty"

def Exception.emptyReduction : Value :=
  Exception.text "reducing over an empty collection is not allowed; consider supplying `init` to the reducer"

def Exception.memorySize : Value :=
  Exception.text "invalid GenericMemory size: the number of elements is either negative or too large for system address width"

def Exception.negativeExponent : Value := Exception.text "`y` cannot be negative."

def Exception.modelled : List String :=
  ["ErrorException", "BoundsError", "DivideError", "KeyError", "InexactError", "DomainError",
   "ArgumentError", "UndefRefError"]

def Exception.bounds (i : Value) : Value := .struct Tag.boundsError [Value.undef, .tuple [i]]

def Exception.argument (msg : Value) : Value := .struct Tag.argumentError [msg]

def PrimTag.raised (p : PrimTag) (kind : String) (vs : List Value) : Value :=
  match p, vs with
  | .ext _, _ => Value.undef
  | _, _ =>
    if kind == "UndefRefError" then .sym Tag.undefRefError else
    match p, vs with
    | .dict .get _ _, [_, key] => .struct Tag.keyError [key]
    | .div _, _ | .fld _, _ | .rem _, _ | .mod _, _
    | .bigDiv, _ | .bigRem, _ | .bigFld, _ | .bigMod, _ => .sym Tag.divideError
    | .toInt _, _ => .struct Tag.inexactError [Value.undef, Value.undef]
    | .floatSqrt, [x] => .struct Tag.domainError [x, Value.undef]
    | .bigPow, [_, n] => .struct Tag.domainError [n, Exception.negativeExponent]
    | .vecGet, [_, i] | .vecSet, [_, _, i] | .vecSlice, [_, i] => Exception.bounds i
    | .vecFirst, _ => Exception.bounds (.int .i64 1)
    | .vecLast, _ => Exception.bounds (.int .i64 0)
    | .vecPop, _ => Exception.argument Exception.emptyArray
    | .vecMaximum _, _ | .vecMinimum _, _ => Exception.argument Exception.emptyReduction
    | .vecJunk _, _ | .vecUndef _, _ | .vecFill _, _ => Exception.argument Exception.memorySize
    | _, _ => if Exception.modelled.contains kind then Value.undef else .struct Tag.opaqueException []

def PrimTag.failure (p : PrimTag) (ext : List External) (vs : List Value) (h : Heap) : PrimResult :=
  let raised := PrimResult.exc p.exceptionName h
  let vector (r : Nat) (k : List Value → PrimResult) := match h[r]? with
    | some (.vec es _) => k es
    | _ => .unsupported
  match p, vs with
  | .dict .get k v, [rows, key] => match IntDict.decode k v rows, IntDict.integer k key with
    | some xs, some i => if (IntDict.lookup i xs).isNone then raised else .unsupported
    | _, _ => .unsupported
  | .div t, [.int u _, .int v _] | .fld t, [.int u _, .int v _]
  | .rem t, [.int u _, .int v _] | .mod t, [.int u _, .int v _] =>
    if u == t && v == t then raised else .unsupported
  | .bigDiv, [a, b] | .bigRem, [a, b] | .bigFld, [a, b] | .bigMod, [a, b] =>
    match a, b with
    | .big _, .int _ 0 | .int _ _, .big 0 | .big _, .big 0 => raised
    | _, _ => .unsupported
  | .toInt _, [.int _ _] | .toInt _, [.big _] | .assertType _, [_]
  | .floatSqrt, [.float _] | .bigPow, [.big _, .int _ _] => raised
  | .vecJunk _, [.int _ n] | .vecUndef _, [.int _ n] | .vecFill _, [_, .int _ n] =>
    if n < 0 then raised else .unsupported
  | .vecGet, [.ref r, .int _ i] => vector r fun es =>
    if 1 ≤ i ∧ i ≤ es.length then .exc "UndefRefError" h else raised
  | .vecSet, [.ref r, _, .int _ _] | .vecSlice, [.ref r, .struct _ [.int _ _, .int _ _]] =>
    vector r fun _ => raised
  | .vecFirst, [.ref r] | .vecLast, [.ref r] | .vecPop, [.ref r] =>
    vector r fun es => if es.isEmpty then raised else .exc "UndefRefError" h
  | .vecMaximum _, [.ref r] | .vecMinimum _, [.ref r] =>
    vector r fun es => if es.isEmpty then raised else .unsupported
  | .vecReverse, [.ref r] => vector r fun _ => .exc "UndefRefError" h
  | .vecReverseInPlace, [.ref r] => match h[r]? with
    | some (.vec es element) =>
      let (_, changed) := Prim.reversePairs es 0 (es.length / 2)
      .exc "UndefRefError" (h.set r (.vec changed element))
    | _ => .unsupported
  | .vecIter, [.ref r, .int _ i] => vector r fun es =>
    if 1 ≤ i ∧ i ≤ es.length then .exc "UndefRefError" h else .unsupported
  | .getMut 0, _ => .unsupported
  | .getMut i, [.ref r] => match h[r]? with
    | some (.mut _ es) => match es[i - 1]? with
      | some (.sym 0) => .exc "UndefRefError" h
      | _ => .unsupported
    | _ => .unsupported
  | .ext k, _ => ext.getD k (fun _ _ => .unsupported) vs h
  | .checked false _ _, _ => .unsupported
  | .checked true cell q, _ =>
    match q.failure ext vs h, cell with
    | .exc kind h', some r =>
      match h'[r]? with
      | some (.mut 4 [_]) => .exc kind (h'.set r (.mut 4 [q.raised kind vs]))
      | _ => .unsupported
    | other, _ => other
  | _, _ => .unsupported

def PrimTag.mayExhaust : PrimTag → Bool
  | .dict .size _ _ => false
  | .bit2 .. | .bit1 .. | .id | .guardDiv _ | .guardFld _ | .guardNonzero | .guardToInt _
  | .guardIndex | .guardNonempty | .guardSqrt => false
  | .add _ | .sub _ | .mul _ | .min _ | .max _ | .abs _ | .neg _ | .div _ | .rem _ | .fld _
  | .mod _ | .wrapTo _ | .toInt _ | .lt | .le | .eq | .ne => false
  | .not | .and | .or | .boolEq | .egal | .field _ | .isa _ | .assertType _ => false
  | .floatAdd | .floatSub | .floatMul | .floatDiv | .floatNeg | .floatAbs | .floatSqrt
  | .floatLt | .floatLe | .floatEq | .floatNe | .floatIsNaN | .floatIsFinite | .floatIsEqual
  | .floatOfInt | .floatFromBits => false
  | .getMut _ | .isAssigned _ => false
  | .rangeFirst _ | .rangeNext _ | .rangeLength | .oneToFirst | .oneToNext => false
  | .vecLength | .vecIsEmpty | .vecGet | .vecFirst | .vecLast | .vecSize => false
  | .swap p | .checked _ _ p => p.mayExhaust
  | _ => true

def PrimTag.multiStep : PrimTag → Bool
  | .dict .put _ _ | .vecPop | .vecReverseInPlace | .vecSort _ | .vecClear | .vecAppend _ _
  | .ext _ => true
  | .swap p | .checked _ _ p => p.multiStep
  | _ => false

def PrimTag.run (p : PrimTag) (ext : List External) (vs : List Value) (h : Heap) : PrimResult :=
  match p.impl ext vs h with
  | some (v, h') => .ok v h'
  | none => p.failure ext vs h

end Vjl
