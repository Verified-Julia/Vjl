/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ContractBindings
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace ContractBindings

theorem clipped_reading_value (x : Int) : Specs.clipped_reading x = min x 7 := rfl

example {args before returned after} (h : reference_reading.spec.post args before returned after) :
    returned = .int .i64 3 := by
  obtain ⟨_, _, _, _, reading, _, _, _, _, _, value, _, _, post⟩ := h
  change reading = 3 at post
  subst reading
  exact value

example {a b c d : Int} {before returned after}
    (h : lib_recorded_value__i64__i64__i64__i64.spec.post [.int .i64 a, .int .i64 b, .int .i64 c, .int .i64 d] before returned after) :
    returned = .int .i64 d ∧ Frame before after [] := by
  obtain ⟨_, _, _, last, reading, args, _, _, _, _, value, _, frame, post⟩ := h
  have fourth := congrArg (fun xs : List Value => xs[3]?) args
  change some (Value.int .i64 d) = some (.int .i64 last) at fourth
  change reading = last at post
  subst reading
  exact ⟨value.trans (Option.some.inj fourth).symm, frame⟩

vjl_program

theorem verified : Claims := by
  vjl_verify for bounded_reading [clipped_reading_value]

end ContractBindings
