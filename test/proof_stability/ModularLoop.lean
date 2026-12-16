/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ModularLoop.Invariant

namespace ModularLoop

vjl_program

theorem count_steps.loop1.proof : count_steps.loop1.Obligations := by vjl_auto2

theorem verified : Claims := by vjl_verify

end ModularLoop
