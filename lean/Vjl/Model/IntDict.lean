/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.IR

namespace Vjl.IntDict

abbrev Entries := List (Int × Int)

def lookup (key : Int) : Entries → Option Int
  | [] => none
  | (k, v) :: rest => if key = k then some v else lookup key rest

def has (xs : Entries) (key : Int) : Bool := (lookup key xs).isSome

def get (xs : Entries) (key fallback : Int) : Int := (lookup key xs).getD fallback

def insert (key value : Int) : Entries → Entries
  | [] => [(key, value)]
  | (k, v) :: rest => if key < k then (key, value) :: (k, v) :: rest else (k, v) :: insert key value rest

def put (xs : Entries) (key value : Int) : Entries :=
  if has xs key then xs.map fun (k, v) => (k, if key = k then value else v)
  else insert key value xs

def insertLimit (k v : IntTy) : Nat := 2^56 / ((max k.bits v.bits) / 8)

def encode (k v : IntTy) (xs : Entries) : Value :=
  .tuple (xs.map fun p => .tuple [.int k p.1, .int v p.2])

def decodePair (k v : IntTy) : Value → Option (Int × Int)
  | .tuple [.int kt key, .int vt value] => if kt = k ∧ vt = v then some (key, value) else none
  | _ => none

def decode (k v : IntTy) : Value → Option Entries
  | .tuple xs => xs.mapM (decodePair k v)
  | _ => none

def integer (t : IntTy) : Value → Option Int
  | .int kind x => if kind = t then some x else none
  | _ => none

def apply (op : DictOp) (k v : IntTy) : List Value → Option Value
  | [] => match op with
    | .empty => some (encode k v [])
    | _ => none
  | raw :: args => do
    let xs ← decode k v raw
    match op, args with
    | .size, [] => return .int .i64 xs.length
    | .has, [key] => return .bool (has xs (← integer k key))
    | .get, [key] => return .int v (← lookup (← integer k key) xs)
    | .getDefault, [key, fallback] => return .int v (get xs (← integer k key) (← integer v fallback))
    | .put, [key, value] =>
      let key ← integer k key
      let value ← integer v value
      guard (has xs key = true ∨ xs.length < insertLimit k v)
      let updated := put xs key value
      guard (IntTy.i64.InRange updated.length)
      return encode k v updated
    | _, _ => none

end Vjl.IntDict
