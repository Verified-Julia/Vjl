/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import IsometryBacktrack.Isometry

open Vjl Vjl.Logic IsoMath

namespace IsometryBacktrack

set_option maxHeartbeats 4000000 in
theorem verified : Claims := by
  vjl_verify
  all_goals
    intro _ _ _ GL _ _ GM _ _ _
    exact ⟨gram_d GL _, fun _ => gram_d GM _⟩

end IsometryBacktrack
