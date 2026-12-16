/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Atoms40
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace Atoms40

vjl_spec spread

vjl_program

set_option maxHeartbeats 400000 in
theorem verified : Claims := by vjl_verify

end Atoms40
