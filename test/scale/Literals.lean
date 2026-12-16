/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Literals
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace Literals

vjl_spec window
vjl_spec shifted
vjl_spec bounded

vjl_program

set_option maxHeartbeats 25000 in
theorem verified : Claims := by vjl_verify

end Literals
