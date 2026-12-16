/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Float64
import Numerical.RelativeError
import Mathlib.Tactic.Ring

namespace Vjl.Binary64

structure RoundingBound (input : ℝ) (result : Binary64) : Prop where
  notNaN : result.isNaN = false
  finite : result.isFinite = true ↔ |input| < ((2 ^ 1024 - 2 ^ 970 : Int) : ℝ)
  error : result.isFinite = true → |(result.toRat : ℝ) - input| ≤ |input| / 2 ^ 53 + 1 / 2 ^ 1075
  negative : (result.less (.zero false) = true ∨ result.isequal (.zero true) = true) ↔ input < 0

theorem RoundingBound.error_after {ε reference estimate : ℝ} {result : Binary64}
    (rounded : RoundingBound estimate result) (approx : Numerical.RelativeError ε reference estimate)
    (finite : result.isFinite = true) :
    |(result.toRat : ℝ) - reference| ≤ |reference| * (ε + (1 + ε) / 2^53) + 1 / 2^1075 := by
  have quantum := div_le_div_of_nonneg_right approx.magnitude.2 (by positivity : 0 ≤ (2 : ℝ)^53)
  calc |(result.toRat : ℝ) - reference| ≤ |(result.toRat : ℝ) - estimate| + |estimate - reference| :=
         abs_sub_le _ _ _
       _ ≤ (|reference| * (1 + ε) / 2^53 + 1/2^1075) + ε * |reference| :=
         add_le_add ((rounded.error finite).trans (add_le_add_left quantum _)) approx
       _ = _ := by ring

end Vjl.Binary64
