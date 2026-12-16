/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.VectorGrowthDispatch
import Vjl.Proof.Logic.Verify

namespace VectorGrowthDispatch

vjl_spec grow_dispatched_caught!
vjl_program

theorem verified : Claims := by
  vjl_verify
  case «grow_dispatched_caught!.entry.unsupported()» => simp_all

end VectorGrowthDispatch
