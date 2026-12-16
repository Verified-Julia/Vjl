/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.SpecAppend
import Vjl.Proof.Logic.Verify

open SpecAppend.Specs renaming extends.value → specExtends
open Vjl Vjl.Logic

namespace SpecAppend

theorem extends_true (x : List Int) (n : Int) : specExtends x n = true := by
  rw [specExtends]
  split
  · rfl
  · apply decide_eq_true
    exact ⟨0, by decide, extends_true (x ++ [0]) n⟩
termination_by (n - (x.length : Int)).toNat
decreasing_by vjl_decreasing

vjl_program

theorem verified : Claims := by
  vjl_verify
  case «f.entry.post(0)» => exact extends_true [] n

end SpecAppend
