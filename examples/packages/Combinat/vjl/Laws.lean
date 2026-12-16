/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify

namespace Combinat.Laws

theorem pairs_range (x : Int) (h₁ : 1 ≤ x) (h₂ : x ≤ 2 ^ 20) :
    0 ≤ (x * (x - 1)).tdiv 2 ∧ (x * (x - 1)).tdiv 2 ≤ 2 ^ 40 := by
  have h₀ : 0 ≤ x * (x - 1) := Int.mul_nonneg (by lia) (by lia)
  have h₃ : x * (x - 1) ≤ 2 ^ 20 * 2 ^ 20 := Int.mul_le_mul h₂ (by lia) (by lia) (by lia)
  rw [Int.tdiv_eq_ediv_of_nonneg h₀]
  generalize x * (x - 1) = y at *
  lia

end Combinat.Laws
