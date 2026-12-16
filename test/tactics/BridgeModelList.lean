/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.BridgeModelList
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace BridgeModelList

vjl_spec row_count

vjl_program

example : ∀ args h, row_count.spec.pre args h → row_count.tspec.toFnSpec.pre args h := by vjl_bridge

example : ∀ args h v h', row_count.spec.pre args h → row_count.tspec.toFnSpec.post args h v h' →
    row_count.spec.post args h v h' := by
  vjl_bridge

end BridgeModelList
