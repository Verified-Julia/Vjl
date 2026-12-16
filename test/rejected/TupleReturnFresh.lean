/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.TupleReturnFresh
import Vjl.Proof.Logic.Verify

namespace TupleReturnFresh

vjl_spec with_length returns fresh
  ensures result.1 = words ∧ result.2.1 = words.length

vjl_program

theorem verified : Claims := by
  vjl_verify

end TupleReturnFresh
