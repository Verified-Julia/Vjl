/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.DictionaryCapacity
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace DictionaryCapacity

vjl_program

example : IntDict.insertLimit .i8 .u8 = 2^56 ∧ IntDict.insertLimit .i16 .i32 = 2^54 ∧
    IntDict.insertLimit .i64 .u128 = 2^52 ∧ IntDict.insertLimit .i128 .u8 = 2^52 := by decide

example (k v : IntTy) (slots count : Nat) (room : count < IntDict.insertLimit k v)
    (layout : slots ≤ 16 * IntDict.insertLimit k v ∨ slots = 32 * IntDict.insertLimit k v ∨
      slots = 64 * IntDict.insertLimit k v) (collision : slots / 64 ≤ count) :
    (if 64000 < count then 2 * slots else 4 * slots) ≤ 64 * IntDict.insertLimit k v := by
  have smallest : 2 * 64001 ≤ IntDict.insertLimit k v := by cases k <;> cases v <;> decide
  split <;> rcases layout with fewer | half | full <;> lia

theorem verified : Claims := by
  vjl_verify
  all_goals have capacity : IntDict.insertLimit .i64 .i128 = 2^52 := by decide
  all_goals simp_all [Obl] <;> lia

end DictionaryCapacity
