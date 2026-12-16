/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.BitIndex
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace BitIndex

vjl_spec pair_entry

vjl_program

theorem obligations : pair_entry.entry.Obligations := by vjl_auto2

theorem verified : Claims := by vjl_verify

end BitIndex
