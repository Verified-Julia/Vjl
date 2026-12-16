/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Float64

namespace SpougeGamma

open Vjl

private abbrev bits := Binary64.ofBits

def halfArgument (n : Int) : Binary64 := (Binary64.ofInt n).mul (bits 0x3fe0000000000000)

def power (k : Int) (factor base : Binary64) : Binary64 :=
  if _h : 0 < k then
    power (k.tdiv 2) (if k.tmod 2 = 1 then factor.mul base else factor) (base.mul base)
  else factor
termination_by k.toNat
decreasing_by rw [Int.tdiv_eq_ediv_of_nonneg (by lia)]; lia

def initialBase (x : Binary64) : Binary64 :=
  (x.add (bits 0x4022000000000000)).sqrt.mul (bits 0x3fe368b2fc6f960a)

def factor (n : Int) : Binary64 :=
  power (n - 1) (bits 0x3f139f38a5498fe2) (initialBase (halfArgument n))

def spougeSum (x : Binary64) : Binary64 :=
  let term (coefficient shift : UInt64) := (bits coefficient).div (x.add (bits shift))
  let s := (bits 0x40040d931ff62706).add ((bits 0x40d7bd501d354ba1).div x)
  let s := s.sub (term 0x40f077b612213aa8 0x3ff0000000000000)
  let s := s.add (term 0x40f15acc19051c92 0x4000000000000000)
  let s := s.sub (term 0x40e15ee048e3e8fe 0x4008000000000000)
  let s := s.add (term 0x40c0e11e6001ef18 0x4010000000000000)
  let s := s.sub (term 0x408d1e77a8b2605e 0x4014000000000000)
  let s := s.add (term 0x40419cad2e7470e0 0x4018000000000000)
  let s := s.sub (term 0x3fd0fc235dccf94b 0x401c000000000000)
  s.add (term 0x3f11ac535635ea64 0x4020000000000000)

def spougeHalf (n : Int) : Binary64 := (factor n).mul (spougeSum (halfArgument n))

end SpougeGamma
