/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ZZUnits
import Vjl.Proof.Logic.Verify
import NemoContracts.ZZRingElemComparison
open Vjl Vjl.Logic
namespace ZZUnits
vjl_program
theorem verified : Claims := by
  vjl_verify grind
  case «lib_cmp__ZZRingElem__i64.Realizable» => zz_cmp_realizable
end ZZUnits
