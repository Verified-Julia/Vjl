/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Dictionary
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace Dictionary

vjl_program

example : ∀ args h, dictionary_replace!.spec.pre args h →
    dictionary_replace!.tspec.toFnSpec.pre args h := by vjl_bridge

example : ∀ args h v h', dictionary_replace!.spec.pre args h →
    dictionary_replace!.tspec.toFnSpec.post args h v h' →
    dictionary_replace!.spec.post args h v h' := by vjl_bridge

end Dictionary
