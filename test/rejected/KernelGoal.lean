/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.KernelGoal
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace KernelGoal

vjl_spec two

vjl_program

theorem verified : Claims := by
  vjl_verify
  case «two.entry.post(1)» =>
    run_tac do (← Lean.Elab.Tactic.getMainGoal).assign (Lean.mkConst ``True.intro)

end KernelGoal
