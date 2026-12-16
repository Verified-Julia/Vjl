/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Arrays20
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace Arrays20

vjl_spec stamp! modifies a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
  distinct a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 a11 a12 a13 a14 a15 a16 a17 a18 a19 a20
  requires 1 ≤ a1.length ∧ 1 ≤ a5.length ∧ 1 ≤ a10.length ∧ 1 ≤ a15.length ∧ 1 ≤ a20.length
  ensures a1⟦1⟧ = 1 ∧ 1 ≤ a1.length ∧ a5⟦1⟧ = 5 ∧ 1 ≤ a5.length ∧
    a10⟦1⟧ = 10 ∧ 1 ≤ a10.length ∧ a15⟦1⟧ = 15 ∧ 1 ≤ a15.length ∧ a20⟦1⟧ = 20 ∧ 1 ≤ a20.length

vjl_spec stamped

vjl_program

set_option maxHeartbeats 1000000 in
theorem verified : Claims := by vjl_verify

end Arrays20
