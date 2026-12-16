/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Shifts
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Shifts

vjl_spec signed_shifts
vjl_spec unsigned_shifts

vjl_program

/--
info: case «signed_shifts.entry.overflow.neg(-8)».«signed_shifts.entry.overflow»
x n : Int
x_range : IntTy.u64.InRange x
n_range : IntTy.i64.InRange n
pre : signed_shifts.requires x n
⊢ Obl Kind.overflow "signed_shifts.entry.overflow.neg(-8)" (IntTy.i64.InRange (-8))
case «signed_shifts.entry.overflow.neg(-3)».«signed_shifts.entry.overflow.2»
x n : Int
x_range : IntTy.u64.InRange x
n_range : IntTy.i64.InRange n
pre : signed_shifts.requires x n
⊢ Obl Kind.overflow "signed_shifts.entry.overflow.neg(-3)" (IntTy.i64.InRange (-3))
case «signed_shifts.entry.overflow.neg(n)».«signed_shifts.entry.overflow.3»
x n : Int
x_range : IntTy.u64.InRange x
n_range : IntTy.i64.InRange n
pre : signed_shifts.requires x n
⊢ Obl Kind.overflow "signed_shifts.entry.overflow.neg(n)"
    (IntTy.i64.InRange (-IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.and n 63)))
case «signed_shifts.entry.post(x,n)».«signed_shifts.entry.post»
x n : Int
x_range : IntTy.u64.InRange x
n_range : IntTy.i64.InRange n
pre : signed_shifts.requires x n
a✝ : 0 ≤ IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.and n 63)
⊢ Obl Kind.post "signed_shifts.entry.post(x,n)"
    (signed_shifts.ensures x n
      (IntTy.u64.wrap
        (BitOp.apply IntTy.u64 BitOp.or
          (IntTy.u64.wrap
            (BitOp.apply IntTy.u64 BitOp.or (IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.shl x (IntTy.u64.wrap 8)))
              (IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.lshr x (IntTy.u64.wrap 3)))))
          (IntTy.u64.wrap
            (BitOp.apply IntTy.u64 BitOp.shl x
              (IntTy.u64.wrap (IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.and n 63))))))))
-/
#guard_msgs in
#vjl_vc signed_shifts.entry.Obligations

/--
info: case «unsigned_shifts.entry.post(x,n)».«unsigned_shifts.entry.post»
x n : Int
x_range : IntTy.u64.InRange x
n_range : IntTy.i64.InRange n
pre : unsigned_shifts.requires x n
⊢ Obl Kind.post "unsigned_shifts.entry.post(x,n)"
    (unsigned_shifts.ensures x n
      (IntTy.u64.wrap
        (BitOp.apply IntTy.u64 BitOp.or
          (IntTy.u64.wrap
            (BitOp.apply IntTy.u64 BitOp.or (IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.shl x 8))
              (IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.lshr x 3))))
          (IntTy.u64.wrap
            (BitOp.apply IntTy.u64 BitOp.shl x
              (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.and n 63))))))))
-/
#guard_msgs in
#vjl_vc unsigned_shifts.entry.Obligations

theorem verified : Claims := by
  vjl_verify
  case «signed_shifts.entry.post(x,n)» => exact (IntTy.wrap_inRange .u64 _).1
  case «unsigned_shifts.entry.post(x,n)» => exact (IntTy.wrap_inRange .u64 _).1

end Shifts
