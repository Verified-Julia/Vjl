/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Bitwise
import Vjl.Proof.Logic.Verify

open Vjl

namespace Partitions

theorem i64_max : IntTy.i64.max = 9223372036854775807 := by decide

theorem i64_min : IntTy.i64.min = -9223372036854775808 := by decide

theorem i128_max : IntTy.i128.max = 170141183460469231731687303715884105727 := by decide

theorem i128_min : IntTy.i128.min = -170141183460469231731687303715884105728 := by decide

theorem half_shift (x : Int) (nonnegative : 0 ≤ x) (fits : x ≤ IntTy.i64.max) :
    IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.ashr x (IntTy.u64.wrap 1)) = x / 2 := by
  have one : IntTy.u64.wrap 1 = 1 := by decide
  have max : IntTy.i64.max = 9223372036854775807 := by decide
  have min : IntTy.i64.min = -9223372036854775808 := by decide
  rw [one, BitOp.apply, ite_eq_left (by decide)]
  apply IntTy.wrap_eq_self
  constructor <;> simp only [Int.toNat_one, Int.pow_one] <;> lia

end Partitions
