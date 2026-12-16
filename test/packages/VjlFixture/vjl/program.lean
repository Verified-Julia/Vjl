/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.VjlFixture.program
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace VjlFixture.program

vjl_program

theorem verified : Claims := by
  vjl_verify grind
  case «double__i32.entry.post.add(x)» | «double__i64.entry.post.add(x)» =>
    simp only [Obl, Specs.twice]
    lia
  case «lib_scale__i64.Realizable» =>
    rintro _ heap ⟨x, rfl, valid, lo, hi⟩
    refine ⟨_, heap, x, 3 * x, rfl, valid, rfl, ?_, Frame.refl .., rfl⟩
    show IntTy.i64.InRange (3 * x)
    exact ⟨by rw [min_i64]; lia, by rw [max_i64]; lia⟩

end VjlFixture.program
