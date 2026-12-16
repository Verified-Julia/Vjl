/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ModularLoop
import Vjl.Proof.Logic.Verify

namespace ModularLoop

vjl_spec count_steps
  requires 0 ≤ n
  ensures result = n

theorem fixed_point.Satisfiable.proof : fixed_point.Satisfiable :=
  ⟨_, [], (43 : Int), rfl, (by decide : Vjl.IntTy.i64.InRange 43), rfl⟩

end ModularLoop
