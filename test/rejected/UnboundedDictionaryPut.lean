/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.UnboundedDictionaryPut
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace UnboundedDictionaryPut

vjl_program

theorem verified : Claims := by
  vjl_verify
  all_goals try
    solve
    | by_cases present : IntDict.has (IntDict.ofFields d.1) key = true <;>
      simp_all [Obl, IntTy.InRange, IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] <;> lia

end UnboundedDictionaryPut
