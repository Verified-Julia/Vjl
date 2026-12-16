/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.BridgeLiteral
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace BridgeLiteral

vjl_spec bounded_index

vjl_program

example : ∀ args h, bounded_index.spec.pre args h → bounded_index.tspec.toFnSpec.pre args h := by vjl_bridge

example : ∀ args h v h', bounded_index.spec.pre args h → bounded_index.tspec.toFnSpec.post args h v h' →
    bounded_index.spec.post args h v h' := by
  vjl_bridge

theorem verified : Claims := by vjl_verify

end BridgeLiteral
