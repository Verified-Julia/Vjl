/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Recursive
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Recursive

vjl_spec triangle
  requires 0 ≤ n ∧ n ≤ 1000
  ensures 2 * result = n * (n + 1)
  decreasing n

vjl_spec total

vjl_program

#guard_msgs in
theorem verified : Claims := by vjl_verify grind

end Recursive
