/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Float64

open Vjl

private def bits (x : Binary64) : String :=
  if x.isNaN then "nan" else toString x.toBits.toNat

private def comparePair (a b : UInt64) : String :=
  let x := Binary64.ofBits a
  let y := Binary64.ofBits b
  String.intercalate " " [bits (x.add y), bits (x.sub y), bits (x.mul y), bits (x.div y),
    if x.less (.zero false) then "domain" else bits x.sqrt, bits x.neg, bits x.abs,
    bits (Binary64.ofInt a.toInt64.toInt), toString (x.less y), toString (x.lessEqual y),
    toString (x.eqIEEE y), toString (x.isequal y), toString x.isFinite]

def main (args : List String) : IO Unit := do
  let [file] := args | throw (IO.userError "expected the operand file")
  for line in (← IO.FS.readFile file).splitOn "\n" do
    if line.isEmpty then continue
    let [a, b] := line.splitOn " " | throw (IO.userError "expected two operands")
    let some a := a.toNat? | throw (IO.userError "invalid first operand")
    let some b := b.toNat? | throw (IO.userError "invalid second operand")
    IO.println (comparePair a.toUInt64 b.toUInt64)
