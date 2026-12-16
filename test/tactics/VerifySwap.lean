/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Swap
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Swap

vjl_spec swap!

vjl_program

example : ∀ args h, swap!.spec.pre args h → swap!.tspec.toFnSpec.pre args h := by vjl_bridge

example : ∀ args h v h', swap!.spec.pre args h → swap!.tspec.toFnSpec.post args h v h' →
    swap!.spec.post args h v h' := by
  vjl_bridge

/--
warning: vjl_verify ran out of heartbeats (maxHeartbeats 100), so it proved nothing and left the top-level claims as goals: «swap!.Claim», «swap!.Satisfiable». The goals of a finished run, and their `case` tags, do not exist. To finish the run, raise the limit with `set_option maxHeartbeats N in` before the theorem.
-/
#guard_msgs in
set_option maxHeartbeats 100 in
example (h : Claims) : Claims := by
  vjl_verify grind
  case «swap!.Claim» => exact h.1
  case «swap!.Satisfiable» => exact h.2

#guard_msgs in
example : Claims := by vjl_verify

theorem verified : Claims := by
  have : swap!.Satisfiable := ⟨[(.sym 16), (.ref 0), (.int .i64 (1)), (.int .i64 (1))], [(.vec [(.int .i64 (0))] (.int .i64))],
    by dsimp only [swap!.spec]; exact ⟨0, ([(0 : Int)] : (List Int)), (1 : Int), (1 : Int), by vjl_witness⟩⟩
  vjl_verify

end Swap
