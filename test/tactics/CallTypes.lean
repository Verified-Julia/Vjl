/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.CallTypes
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace CallTypes

vjl_spec clear_first!
vjl_spec refresh_words!
vjl_program

theorem verified : Claims := by
  vjl_verify
  all_goals
    intro i hi
    obtain ⟨lo, last⟩ := mem_irange.mp hi
    exact (inRange_idx (t := .u64) (by assumption) lo last).2

end CallTypes
