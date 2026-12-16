/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.SeenMark
import Orbmod2.SeenScan
import Orbmod2.SeenCheck

open Vjl Vjl.Logic Orbmod2.Seen

namespace Orbmod2.Algorithm

theorem _is_new_mod2__inbounds!.proof : _is_new_mod2__inbounds!.Obligations := by orb_mark_vcs

theorem _is_new_mod2__inbounds!.Satisfiable.proof : _is_new_mod2__inbounds!.Satisfiable := _is_new_mod2!.Satisfiable.proof

end Orbmod2.Algorithm
