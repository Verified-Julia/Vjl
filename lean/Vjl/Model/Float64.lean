/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Init.Data.Nat.Sqrt.Basic
import Init.Data.Rat.Basic
import Init.Data.UInt.Lemmas

namespace Vjl

structure Binary64 where
  toBits : UInt64
  deriving Repr, Inhabited, DecidableEq

namespace Binary64

abbrev ofBits := Binary64.mk

def fractionSize : Nat := 2 ^ 52
def signMask : Nat := 2 ^ 63
def magnitude (x : Binary64) : Nat := x.toBits.toNat % signMask
def sign (x : Binary64) : Bool := signMask ≤ x.toBits.toNat
def exponent (x : Binary64) : Nat := x.magnitude / fractionSize
def fraction (x : Binary64) : Nat := x.magnitude % fractionSize
def isZero (x : Binary64) : Bool := x.magnitude == 0
def isNaN (x : Binary64) : Bool := x.exponent == 2047 && x.fraction != 0
def isInf (x : Binary64) : Bool := x.magnitude == 2047 * fractionSize
def isFinite (x : Binary64) : Bool := x.exponent != 2047

def pack (negative : Bool) (mag : Nat) : Binary64 :=
  ofBits ((if negative then signMask + mag else mag).toUInt64)

def zero (negative : Bool) : Binary64 := pack negative 0
def infinity (negative : Bool) : Binary64 := pack negative (2047 * fractionSize)
def nan : Binary64 := ofBits 0x7ff8000000000000
def neg (x : Binary64) : Binary64 := ofBits (x.toBits ^^^ 0x8000000000000000)
def abs (x : Binary64) : Binary64 := ofBits x.magnitude.toUInt64

def eqIEEE (x y : Binary64) : Bool :=
  !x.isNaN && !y.isNaN && (x.toBits == y.toBits || (x.isZero && y.isZero))

def isequal (x y : Binary64) : Bool :=
  x.toBits == y.toBits || (x.isNaN && y.isNaN)

def less (x y : Binary64) : Bool :=
  !x.isNaN && !y.isNaN && !(x.isZero && y.isZero) &&
    (if x.sign != y.sign then x.sign else if x.sign then y.magnitude < x.magnitude else x.magnitude < y.magnitude)

def lessEqual (x y : Binary64) : Bool := x.less y || x.eqIEEE y

def significand (x : Binary64) : Nat :=
  if x.exponent == 0 then x.fraction else fractionSize + x.fraction

def scale (x : Binary64) : Int := (max 1 x.exponent : Nat) - (1075 : Int)

def toRat (x : Binary64) : Rat :=
  (if x.sign then -1 else 1) * (x.significand : Rat) * (2 : Rat) ^ x.scale

def decompose (x : Binary64) : Int × Int × Int :=
  let sign : Int := if x.sign then -1 else 1
  if x.isNaN then (0, 0, 0)
  else if x.isInf then (sign, 0, 0)
  else (x.significand, x.scale, sign)

private def shifted (n : Nat) (k : Int) : Nat := n <<< k.toNat

private def floorLogRatio (n d : Nat) : Int :=
  let e := (n.log2 : Int) - d.log2
  if shifted n (-e) < shifted d e then e - 1 else e

private def roundNearest (q remainder divisor : Nat) : Nat :=
  if remainder * 2 > divisor || (remainder * 2 == divisor && q % 2 == 1) then q + 1 else q

private def encodeRounded (negative : Bool) (q : Nat) (place : Int) : Binary64 :=
  if q < fractionSize then pack negative q
  else
    let carry := q ≥ 2 * fractionSize
    let biased := place + 1075 + (if carry then 1 else 0)
    if biased ≥ 2047 then infinity negative
    else pack negative (biased.toNat * fractionSize + (if carry then q / 2 else q) - fractionSize)

private def roundRatio (negative : Bool) (n d : Nat) (power : Int) : Binary64 :=
  if n == 0 then zero negative
  else
    let place := max (-1074) (floorLogRatio n d + power - 52)
    let numerator := shifted n (power - place)
    let denominator := shifted d (place - power)
    encodeRounded negative (roundNearest (numerator / denominator) (numerator % denominator) denominator) place

def ofInt (n : Int) : Binary64 := roundRatio (n < 0) n.natAbs 1 0

private def signedAt (x : Binary64) (place : Int) : Int :=
  let n : Int := shifted x.significand (x.scale - place)
  if x.sign then -n else n

def add (x y : Binary64) : Binary64 :=
  if x.isNaN || y.isNaN || (x.isInf && y.isInf && x.sign != y.sign) then nan
  else if x.isInf then x
  else if y.isInf then y
  else
    let place := min x.scale y.scale
    let sum := signedAt x place + signedAt y place
    roundRatio (sum < 0 || (sum == 0 && x.sign && y.sign)) sum.natAbs 1 place

def sub (x y : Binary64) : Binary64 := add x y.neg

def mul (x y : Binary64) : Binary64 :=
  let s := x.sign != y.sign
  if x.isNaN || y.isNaN || (x.isZero && y.isInf) || (x.isInf && y.isZero) then nan
  else if x.isInf || y.isInf then infinity s
  else roundRatio s (x.significand * y.significand) 1 (x.scale + y.scale)

def div (x y : Binary64) : Binary64 :=
  let s := x.sign != y.sign
  if x.isNaN || y.isNaN || (x.isZero && y.isZero) || (x.isInf && y.isInf) then nan
  else if x.isInf || y.isZero then infinity s
  else if y.isInf then zero s
  else roundRatio s x.significand y.significand (x.scale - y.scale)

def sqrt (x : Binary64) : Binary64 :=
  if x.isNaN then nan
  else if x.isZero then x
  else if x.sign then nan
  else if x.isInf then x
  else
    let place := ((x.significand.log2 : Int) + x.scale) / 2 - 52
    let numerator := shifted x.significand (x.scale - 2 * place)
    let denominator := shifted 1 (2 * place - x.scale)
    let q := (numerator / denominator).sqrt
    let midpoint := (2 * q + 1) ^ 2 * denominator
    let up := 4 * numerator > midpoint || (4 * numerator == midpoint && q % 2 == 1)
    encodeRounded false (if up then q + 1 else q) place

end Binary64
end Vjl
