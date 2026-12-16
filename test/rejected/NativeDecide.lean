/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.NativeDecide
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic
namespace NativeDecide
theorem pow : (2 : Nat) ^ 64 % 7 = 2 := by native_decide
vjl_spec one
vjl_program
theorem verified : Claims := by
  have _used := pow
  vjl_verify
end NativeDecide
