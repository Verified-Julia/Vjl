/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.HelperApart
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace HelperApart

vjl_spec extend! modifies x apart rows x
  requires 0 ≤ n ∧ (x.length : Int) + n < 1000
  ensures (x.length : Int) = (old_x.length : Int) + n
  decreasing n

vjl_program

theorem verified : Claims := by vjl_verify grind

end HelperApart
