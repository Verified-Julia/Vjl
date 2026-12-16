/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Obligations
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace Obligations

vjl_spec digest

vjl_program

set_option maxHeartbeats 300000 in
theorem verified : Claims := by vjl_verify grind

end Obligations
