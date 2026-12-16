/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.VectorGrowthCatch
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace VectorGrowthCatch

vjl_spec grow_caught!
vjl_program

theorem verified : Claims := by vjl_verify

end VectorGrowthCatch
