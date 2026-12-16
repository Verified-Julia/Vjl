/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace Nemo

def comparison (a b : Int) : Int := if a < b then -1 else if a = b then 0 else 1

theorem comparison_negative (a b : Int) : comparison a b < 0 ↔ a < b := by
  unfold comparison
  split <;> (try split) <;> lia

theorem comparison_zero (a b : Int) : comparison a b = 0 ↔ a = b := by
  unfold comparison
  split <;> (try split) <;> lia

theorem comparison_i32 (a b : Int) : IntTy.i32.InRange (comparison a b) := by
  unfold comparison
  split <;> (try split) <;> decide

theorem comparison_i64 (a b : Int) : IntTy.i64.InRange (comparison a b) := by
  unfold comparison
  split <;> (try split) <;> decide

macro "zz_cmp_realizable" : tactic =>
  `(tactic|
    (intro _ heap admitted
     obtain ⟨a, b, arguments, valid_a, valid_b, _⟩ := admitted
     subst arguments
     refine ⟨_, heap, a, b, Nemo.comparison a b, rfl, valid_a, valid_b, rfl, ?_, Frame.refl .., ?_⟩
     all_goals first
       | exact trivial
       | exact Nemo.comparison_i32 a b
       | exact Nemo.comparison_i64 a b
       | (simp [vjl_simp, Nemo.comparison_negative, Nemo.comparison_zero] <;> trivial)))

end Nemo
