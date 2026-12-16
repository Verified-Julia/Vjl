/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.FramesOff
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace FramesOff

set_option vjl.loopFrames false

vjl_spec room_sum
vjl_loop room_sum.loop1
  invariant 0 ≤ i ∧ i ≤ n ∧ 0 ≤ acc ∧ acc ≤ i * 32767
  decreasing n - i

vjl_program

theorem verified : Claims := by vjl_verify

end FramesOff
