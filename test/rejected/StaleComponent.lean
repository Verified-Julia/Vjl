/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.StaleComponent
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace StaleComponent

vjl_spec next_of
  requires 0 ≤ n ∧ n ≤ 100
  ensures result.1 = n ∧ result.2.1 = n + 1
vjl_spec stale_component
vjl_loop stale_component.loop1
  invariant 0 ≤ i ∧ i ≤ 10
  decreasing 10 - i

vjl_program

theorem verified : Claims := by vjl_verify

end StaleComponent
