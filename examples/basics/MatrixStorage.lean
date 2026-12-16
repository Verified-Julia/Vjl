/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.MatrixStorage
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace MatrixStorage

vjl_program

theorem verified : Claims := by
  vjl_verify grind
  case «write_last_column!.Satisfiable» =>
    refine ⟨_, [.vec (List.replicate 6 (.int .i64 0)) (.int .i64)], 0, List.replicate 6 0, 0, rfl, ?_⟩
    vjl_witness
  case «resize_fresh_buffer.entry.post(x)» => rfl

end MatrixStorage
