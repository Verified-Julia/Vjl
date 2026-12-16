/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Refinement
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace Refinement

def upper (n : Int) := if n < 0 then 0 else n + 1
def interval (n : Int) := if n < 0 then (n + 1, n) else (n, n + 1)

vjl_spec successor ensures result = upper n
vjl_spec bounds ensures (result.1, result.2.1) = interval n
vjl_program

theorem successor.proof : successor.Obligations := by
  vjl_auto2
  change _ = upper _
  simp [upper, if_neg (by lia : ¬n < 0)]

theorem bounds.proof : bounds.Obligations := by
  vjl_auto2
  change _ = interval _
  simp [interval, if_neg (by lia : ¬n < 0)]

theorem successor_contract {n : Int} (hn : 0 ≤ n) : successor.ensures n (upper n) := by
  change n < upper n
  simp [upper, if_neg (by lia : ¬n < 0)]

theorem bounds_contract {n : Int} (hn : bounds.requires n) : bounds.ensures n (interval n) := by
  change 0 ≤ n at hn
  change (interval n).1 < (interval n).2
  simp [interval, if_neg (by lia : ¬n < 0)]

theorem successor_negative {n : Int} (hn : n < 0) : successor.ensures n (upper n) := by
  change n < upper n
  simp [upper, hn]

theorem verified : Claims := by
  fail_if_success solve | vjl_verify [bounds_contract] for bounds [successor_contract]
  fail_if_success solve | vjl_verify [successor_contract] for successor [bounds_contract]
  fail_if_success solve | vjl_verify [successor_negative, bounds_contract]
  vjl_verify [successor_negative, successor_contract] for bounds [bounds_contract]

end Refinement
