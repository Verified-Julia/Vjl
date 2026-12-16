/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.TupleReturn
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace TupleReturn

vjl_spec pack_one returns fresh
  ensures result.1 = [x] ∧ result.2.1 = 1

vjl_spec read_after_write

vjl_spec nested_words returns fresh
  ensures result.1 = x ∧ result.2.1.1 = [x] ∧ result.2.1.2.1 = [x]

vjl_spec read_nested
vjl_program

theorem verified : Claims := by
  vjl_verify
  all_goals simp_all [Obl, idx]

end TupleReturn
