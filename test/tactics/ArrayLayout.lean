/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ArrayLayout
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace ArrayLayout

vjl_spec caught_large_array
vjl_spec singleton_storage
vjl_spec boxed_length
vjl_spec concat_rows
vjl_program

theorem verified : Claims := by
  vjl_verify
  case «caught_large_array.Satisfiable» =>
    exact ⟨_, [], 2^60, rfl, (by decide : IntTy.i64.InRange (2^60)),
      by show (2 : Int) ^ 60 > Int.tdiv IntTy.i64.max 16; decide⟩

end ArrayLayout
