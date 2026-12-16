/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ForLoop
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace ForLoop

vjl_spec sum_upto

vjl_loop sum_upto.loop1
  invariant i_next.1 = i_next.2.1 ∧ 1 ≤ i_next.1 ∧ i_next.1 ≤ n ∧ i_iter.1 = 1 ∧ i_iter.2.1 = max n 0 ∧
    s = (i_next.1 - 1) * i_next.1 / 2
  decreasing n - i_next.1

vjl_spec last_or_zero

vjl_loop last_or_zero.loop1
  invariant x_iter = xs ∧ 2 ≤ x_next.2.1 ∧ x_next.2.1 ≤ (xs.length : Int) + 1 ∧
    x_next.1 = xs⟦x_next.2.1 - 1⟧
  decreasing (xs.length : Int) + 1 - x_next.2.1

vjl_program

#guard_msgs in
theorem verified : Claims := by vjl_verify grind

end ForLoop
