/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.TypedContract
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace TypedContract

vjl_spec pair_sum
vjl_spec first_byte
vjl_spec row_byte

vjl_program

example : ∀ args h, row_byte.spec.pre args h → row_byte.tspec.toFnSpec.pre args h := by vjl_bridge

example : ∀ args h v h', row_byte.spec.pre args h → row_byte.tspec.toFnSpec.post args h v h' →
    row_byte.spec.post args h v h' := by
  vjl_bridge

theorem verified : Claims := by vjl_verify

end TypedContract
