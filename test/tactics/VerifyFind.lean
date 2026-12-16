/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Find
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Find

vjl_spec find

vjl_loop find.loop1
  invariant i = i_state ∧ i_iter.1 ≤ i ∧ i ≤ i_iter.2.1 ∧ i_iter.1 = 1 ∧ i_iter.2.1 = max (v.length : Int) (1 - 1) ∧
    ∀ k ∈ irange 1 (i - 1), v⟦k⟧ ≠ x
  decreasing (v.length : Int) - i

vjl_program

/--
info: def Find.find.tspec : TSpec :=
{ name := "find", sig := find.sig, pre := fun xs => find.requires xs.snd.fst xs.snd.snd.fst,
  post := fun xs₀ xs r => find.ensures xs₀.snd.fst xs₀.snd.snd.fst r, cuts := [(10, find.loop1.cut)] }
-/
#guard_msgs in
#print find.tspec

example : ∀ args h, find.spec.pre args h → find.tspec.toFnSpec.pre args h := by vjl_bridge

example : ∀ args h v h', find.spec.pre args h → find.tspec.toFnSpec.post args h v h' →
    find.spec.post args h v h' := by
  vjl_bridge

theorem verified : Claims := by vjl_verify

end Find
