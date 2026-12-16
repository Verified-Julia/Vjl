/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Wrapping
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Wrapping

vjl_spec fnv_step
vjl_wrapping fnv_step

vjl_spec checked_step

vjl_spec unsigned_step

vjl_program

/--
info: case «fnv_step.entry.post(h,b)».«fnv_step.entry.post»
h b : Int
h_range : IntTy.u64.InRange h
b_range : IntTy.u64.InRange b
pre : fnv_step.requires h b
⊢ Obl Kind.post "fnv_step.entry.post(h,b)"
    (fnv_step.ensures h b (IntTy.u64.wrap (IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.xor h b) * 1099511628211)))
-/
#guard_msgs in
#vjl_vc fnv_step.entry.Obligations

/--
info: case «checked_step.entry.overflow.mul(h)».«checked_step.entry.overflow»
h : Int
h_range : IntTy.i64.InRange h
pre : checked_step.requires h
⊢ Obl Kind.overflow "checked_step.entry.overflow.mul(h)@L12" (IntTy.i64.InRange (h * 3))
case «checked_step.entry.post.mul(h)».«checked_step.entry.post»
h : Int
h_range : IntTy.i64.InRange h
pre : checked_step.requires h
⊢ Obl Kind.post "checked_step.entry.post.mul(h)" (checked_step.ensures h (h * 3))
-/
#guard_msgs in
#vjl_vc checked_step.entry.Obligations

/--
info: case «unsigned_step.entry.post(h)».«unsigned_step.entry.post»
h : Int
h_range : IntTy.u64.InRange h
pre : unsigned_step.requires h
⊢ Obl Kind.post "unsigned_step.entry.post(h)" (unsigned_step.ensures h (IntTy.u64.wrap (h * 3)))
-/
#guard_msgs in
#vjl_vc unsigned_step.entry.Obligations

theorem verified : Claims := by
  vjl_verify
  case «fnv_step.entry.post(h,b)» =>
    show IntTy.u64.wrap _ = _
    rw [IntTy.wrap_unsigned rfl, Int.fmod_eq_emod_of_nonneg _ (by decide)]
    rfl
  case «unsigned_step.entry.post(h)» =>
    show IntTy.u64.wrap _ = _
    rw [IntTy.wrap_unsigned rfl, Int.fmod_eq_emod_of_nonneg _ (by decide)]
    rfl

end Wrapping

example (n : Int) (h : IntTy.u64.InRange n) (lt : n < 100) :
    IntTy.u64.wrap (n + IntTy.u64.wrap 1) = n + 1 := by
  vjl_unwrap

example (n : Int) (_ : IntTy.u64.InRange n) : IntTy.u64.wrap (n + 1) = n + 1 ∨ True := by
  vjl_unwrap
  guard_target =ₛ IntTy.u64.wrap (n + 1) = n + 1 ∨ True
  exact Or.inr trivial

example (n : Int) (h : IntTy.u64.InRange n) (lt : n < 100) (k : IntTy.u64.wrap (n + 1) = 7) : n = 6 := by
  vjl_unwrap at *
  lia
