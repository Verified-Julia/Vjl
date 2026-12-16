/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.DictContract
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace DictContract

vjl_program

example : ∀ args h, store!.spec.pre args h → store!.tspec.toFnSpec.pre args h := by vjl_bridge

example : ∀ args h v h', store!.spec.pre args h → store!.tspec.toFnSpec.post args h v h' →
    store!.spec.post args h v h' := by
  vjl_bridge

example : ∀ args h v h', present_value.spec.pre args h → present_value.tspec.toFnSpec.post args h v h' →
    present_value.spec.post args h v h' := by
  vjl_bridge

theorem verified : Claims := by
  vjl_verify
  case «store!.entry.overflow(d,key)» =>
    simp only [Obl, IntDict.length_ofFields] at pre ⊢
    have limit : IntDict.insertLimit .i16 .i32 = 2 ^ 54 := by decide
    exact Or.inr (by rw [limit]; lia)
  case «store!.entry.overflow(d,key,value)» =>
    simp only [Obl, IntDict.length_put, IntDict.length_ofFields] at pre ⊢
    split <;> simp only [inRange_i64] <;> lia
  case «count!.entry.overflow.add(d,key)» =>
    have rows : ∀ x ∈ d.1, IntTy.i16.InRange x.1 ∧ IntTy.i32.InRange x.2.1 ∧ True := by assumption
    have entry := IntDict.get_ofFields_inRange (t := .i32) (fallback := 0)
      (fun row member => (rows row member).2.1) key (by decide)
    unfold Obl
    vjl_lia [entry]

end DictContract
