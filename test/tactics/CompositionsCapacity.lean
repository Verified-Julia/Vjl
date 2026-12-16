/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Compositions

open Vjl Compositions

example : compositions.requires 60 ∧ ¬compositions.requires 61 := by
  change (1 ≤ (60 : Int) ∧ (60 : Int) ≤ 60) ∧ ¬(1 ≤ (61 : Int) ∧ 61 ≤ 60)
  decide

example : (2:Int)^59 * 8 ≤ IntTy.i64.max - 2 ∧ IntTy.i64.max - 2 < (2:Int)^60 * 8 := by decide
