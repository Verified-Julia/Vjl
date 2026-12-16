/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.NestedRowAlias
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace NestedRowAlias

vjl_spec extend! modifies x apart rows x
  requires (x.length : Int) < 1000
  ensures x = old_x ++ [a]

vjl_program

theorem verified : Claims := by vjl_verify grind

end NestedRowAlias
