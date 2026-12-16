/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Library
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Library

vjl_spec root_floor

vjl_program

example : ∀ args h, lib_isqrt__i64.tspec.toFnSpec.pre args h → lib_isqrt__i64.spec.pre args h := by vjl_bridge

example : ∀ args h v h', lib_isqrt__i64.tspec.toFnSpec.pre args h → lib_isqrt__i64.spec.post args h v h' →
    lib_isqrt__i64.tspec.toFnSpec.post args h v h' := by
  vjl_bridge

example : ∀ args h, lib_push_bang__vec_i64__i64.tspec.toFnSpec.pre args h →
    lib_push_bang__vec_i64__i64.spec.pre args h := by vjl_bridge

example : ∀ args h v h', lib_push_bang__vec_i64__i64.tspec.toFnSpec.pre args h →
    lib_push_bang__vec_i64__i64.spec.post args h v h' →
    lib_push_bang__vec_i64__i64.tspec.toFnSpec.post args h v h' := by
  vjl_bridge

example (e0 : Library) (l0 : LibSpec e0 lib_isqrt__i64.spec) : LibSpec e0 lib_isqrt__i64.tspec.toFnSpec :=
  LibSpec.weaken l0 (by vjl_bridge) (by vjl_bridge)

/--
error: unsolved goals
case «lib_isqrt__i64.Realizable»
⊢ lib_isqrt__i64.Realizable

case «lib_push_bang__vec_i64__i64.Realizable»
⊢ lib_push_bang__vec_i64__i64.Realizable
-/
#guard_msgs in
example : Claims := by vjl_verify

example (s : root_floor.Satisfiable) (r0 : lib_isqrt__i64.Realizable)
    (r1 : lib_push_bang__vec_i64__i64.Realizable) : Claims := by
  vjl_verify

end Library
