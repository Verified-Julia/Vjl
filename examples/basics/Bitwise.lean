/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Bitwise
import Vjl.Proof.Bitwise
import Vjl.Proof.Logic.Verify

open Vjl

namespace Bitwise

vjl_program

private theorem population_bounds (x : Int) :
    0 ≤ IntTy.i64.wrap (IntTy.u64.wrap (BitFn.apply .u64 .ones x)) ∧
    IntTy.i64.wrap (IntTy.u64.wrap (BitFn.apply .u64 .ones x)) ≤ 64 :=
  BitFn.count_i64_bounds .u64 .ones (by intro h; cases h) x

theorem verified : Claims := by
  vjl_verify for low_bit [BitOp.and_one] for cancel_mask [BitOp.xor_twice]
    for population [population_bounds]
  case «sign_fill.entry.post(x)» => exact BitOp.ashr_saturated (by decide) x 32 (by decide)
  case «shift_byte.entry.convert(n).2» =>
    simp only [Logic.Obl, IntTy.wrap, IntTy.min, IntTy.signed, IntTy.bits]
    lia

end Bitwise
