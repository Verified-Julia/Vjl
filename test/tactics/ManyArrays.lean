/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ManyArrays
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace ManyArrays

vjl_spec many! modifies a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  distinct a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12
  requires 1 ≤ a1.length
  ensures a1.length = old_a1.length

example : many!.sig.apart.length = 66 := rfl

vjl_spec caller

vjl_program

/-- info: kernel accepts the reduced VC; 15 goals -/
#guard_msgs in
set_option maxHeartbeats 100000 in
#vjl_vc_kernel SVC.part tprog tannot 0 0

set_option maxHeartbeats 1000000 in
theorem verified : Claims := by vjl_verify

end ManyArrays
