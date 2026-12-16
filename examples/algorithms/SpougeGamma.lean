/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import SpougeGamma.Execution

namespace SpougeGamma

open Vjl Vjl.Logic

theorem verified : Claims := by
  vjl_verify [half_contract, interval_contract]

end SpougeGamma
