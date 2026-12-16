/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.WrappingCallee
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace WrappingCallee

vjl_wrapping inner_add
vjl_spec outer

vjl_program

theorem verified : Claims := by vjl_verify

end WrappingCallee
