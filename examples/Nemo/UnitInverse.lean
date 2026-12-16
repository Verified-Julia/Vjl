/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.UnitInverse
import Vjl.Proof.Logic.Verify
import Nemo.ZZRingElemComparison
open Vjl Vjl.Logic
namespace UnitInverse
vjl_program
theorem verified : Claims := by
  vjl_verify grind
  case «lib_cmp__ZZRingElem__ZZRingElem.Realizable» | «lib_cmp__ZZRingElem__i64.Realizable» |
      «lib_cmp__ZZRingElem__u64.Realizable» => zz_cmp_realizable
end UnitInverse
