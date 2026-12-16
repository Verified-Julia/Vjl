/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Exceptions
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace Exceptions

vjl_program

theorem verified : Claims := by
  vjl_verify grind
  case «first_failure.entry.post(0)» => simp_all [IntDict.has_empty]
  case «negative_root.entry.post(3)» => simp_all [Binary64.less, Binary64.eqIEEE]

end Exceptions
