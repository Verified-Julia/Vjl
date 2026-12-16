/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Library

open Vjl

namespace Orbmod2.Algorithm

open Specs renaming matrix_encoding → Encoded
open Specs.reaches_vector.value renaming ok → specReachDefined

theorem reaches_defined_encoded {gens : List (List Int)}
    (encoded : ∀ i ∈ irange 1 gens.length, Encoded gens⟦i⟧) (x y depth : Int) :
    specReachDefined gens x y depth = true := by
  by_cases positive : 0 ≤ depth
  · obtain ⟨k, rfl⟩ : ∃ k : Nat, depth = k := ⟨depth.toNat, (Int.toNat_of_nonneg positive).symm⟩
    induction k generalizing x y with
    | zero => rw [specReachDefined, decide_eq_true_eq]; simp
    | succ k ih =>
      rw [specReachDefined, decide_eq_true_eq]
      intro _ _ i hi _
      exact ⟨row_image_defined (encoded _ hi) x, by simpa using ih _ _⟩
  · rw [specReachDefined, decide_eq_true_eq]
    simp [show ¬(0 < depth) by lia]

end Orbmod2.Algorithm
