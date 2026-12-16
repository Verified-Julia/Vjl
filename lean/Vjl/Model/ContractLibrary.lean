/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Contract

namespace Vjl.Contract.Library

def bit (x j : Int) : Int := (x >>> j.toNat) % 2

def streamBit (d : List Int) (q : Int) : Int :=
  if 0 ≤ q ∧ q < 8 * (d.length : Int) then bit d⟦q / 8 + 1⟧ (q % 8) else 0

def readBits (d : List Int) (p : Int) : Nat → Int
  | 0 => 0
  | n + 1 => streamBit d p + 2 * readBits d (p + 1) n

def lsbBits (d : List Int) (p n : Int) : Int := readBits d p n.toNat

def streamBitMsb (d : List Int) (q : Int) : Int :=
  if 0 ≤ q ∧ q < 8 * (d.length : Int) then bit d⟦q / 8 + 1⟧ (7 - q % 8) else 0

def readBitsMsb (d : List Int) (p : Int) : Nat → Int
  | 0 => 0
  | n + 1 => streamBitMsb d p * 2 ^ n + readBitsMsb d (p + 1) n

def msbBits (d : List Int) (p n : Int) : Int := readBitsMsb d p n.toNat

def slice {α : Type} (xs : List α) (a b : Int) : List α :=
  (xs.drop (max a 1 - 1).toNat).take (min b xs.length - max a 1 + 1).toNat

def bits (x lo n : Int) : Int := (x >>> lo.toNat) % 2 ^ n.toNat

def reverseBitsNat (x : Int) : Nat → Int
  | 0 => 0
  | n + 1 => bit x 0 * 2 ^ n + reverseBitsNat (x >>> 1) n

def reverseBits (x n : Int) : Int := reverseBitsNat x n.toNat

def popcountNat (n : Nat) : Nat :=
  if h : n = 0 then 0 else n % 2 + popcountNat (n / 2)
termination_by n
decreasing_by exact Nat.div_lt_self (Nat.pos_of_ne_zero h) (by decide)

def popcount (x : Int) : Int := popcountNat x.toNat

def sorted : List Int → Bool
  | a :: b :: rest => decide (a ≤ b) && sorted (b :: rest)
  | _ => true

def maximum : List Int → Int
  | [] => 0
  | [a] => a
  | a :: b :: rest => max a (maximum (b :: rest))

def minimum : List Int → Int
  | [] => 0
  | [a] => a
  | a :: b :: rest => min a (minimum (b :: rest))

def firstTrue : List Bool → Option Nat
  | [] => none
  | true :: _ => some 0
  | false :: rest => (firstTrue rest).map (· + 1)

def findFirst (bs : List Bool) (fallback : Int) : Int :=
  match firstTrue bs with
  | some i => (i : Int) + 1
  | none => fallback

end Vjl.Contract.Library
