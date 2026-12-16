/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.ActionVerify
import Orbmod2.PackVerify
import Orbmod2.SeenVerify
import Orbmod2.Definitions
import Orbmod2.Entry
import Orbmod2.OuterVerify
import Orbmod2.Loop2

namespace Orbmod2.Algorithm

theorem verified : Claims := by vjl_verify

end Orbmod2.Algorithm
