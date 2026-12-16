/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.VectorGrowth
import Vjl.Proof.VectorGrowth
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

example {offset capacity old added : Nat} (valid : offset+old ≤ capacity) (header : capacity ≤ 2^60-1)
    (delta : added ≤ 8070450532247928832) (length : old+added ≤ 450137562755451057) :
    ArrayGrowth.growEndFits (2^60-1) offset capacity old added := by
  apply ArrayGrowth.unknown_header (backing := 2^60-1) (limit := 450137562755451057)
  all_goals first | assumption | decide | exact Nat.le_trans (Nat.add_le_add_left delta _) (by decide)

example {offset capacity old added : Nat} (valid : offset+old ≤ capacity) (header : capacity ≤ 2^63-2)
    (delta : added ≤ 1) (length : old+added ≤ 1844674407370955161) :
    ArrayGrowth.growEndFits (2^63-3) offset capacity old added := by
  apply ArrayGrowth.unknown_header (backing := 2^63-2) (limit := 1844674407370955161)
  all_goals first | assumption | decide | exact Nat.le_trans (Nat.add_le_add_left delta _) (by decide)

namespace VectorGrowth

vjl_spec grow_small!
vjl_spec grow_after_dispatch
vjl_spec getindex__Base__vec_i64__GrowthKey modifies v
  requires v.length = 1
  ensures v = old_v ++ [10, 20, 30, 40] ∧ result = 5
vjl_spec grow_dispatched!
vjl_spec append_to_new
vjl_spec append_to_self
vjl_spec append_rows
vjl_program

theorem verified : Claims := by
  vjl_verify
  all_goals simp_all [Obl, Prim.appendFits, idx, Int.min_def, IntTy.max, IntTy.bits, IntTy.signed] <;> lia

end VectorGrowth
