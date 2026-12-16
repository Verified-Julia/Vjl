/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.SpecDivisionMeasure
import Vjl.Proof.Logic.Verify
open Vjl

namespace SpecDivisionMeasure

example (a b : Int) (h : ¬b = 0) :
    (if Int.fmod a b < 0 then -Int.fmod a b else Int.fmod a b).toNat < (if b < 0 then -b else b).toNat := by
  vjl_division_facts
  lia

example (a b : Int) (h : ¬b = 0) :
    (if Int.tmod a b < 0 then -Int.tmod a b else Int.tmod a b).toNat < (if b < 0 then -b else b).toNat := by
  vjl_division_facts
  lia

example (n : Int) (h : ¬n ≤ 0) : (Int.tdiv n 2).toNat < n.toNat := by
  vjl_division_facts
  lia

end SpecDivisionMeasure
