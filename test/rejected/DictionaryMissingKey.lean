/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.DictionaryMissingKey
import Vjl.Proof.Logic.Verify

open Vjl

namespace DictionaryMissingKey

vjl_program

theorem verified : Claims := by
  vjl_verify
  all_goals simp_all [Logic.Obl]

end DictionaryMissingKey
