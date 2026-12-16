/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

namespace Vjl.ReducedResidues

theorem fmod_of_shift (a r n k : Int) (nonnegative : 0 ≤ r) (reduced : r < n) (shift : a = r + n * k) :
    a.fmod n = r := by
  rw [Int.fmod_eq_emod_of_nonneg _ (by lia), shift, Int.add_mul_emod_self_left,
    Int.emod_eq_of_lt nonnegative reduced]

theorem negated_residue (x n : Int) (nonnegative : 0 ≤ x) (reduced : x < n) :
    (-x).fmod n = if x = 0 then 0 else n - x := by
  split
  · exact fmod_of_shift _ _ n 0 (by lia) (by lia) (by lia)
  · exact fmod_of_shift _ _ n (-1) (by lia) (by lia) (by lia)

theorem added_residues (x y n : Int) (nonnegative_x : 0 ≤ x) (reduced_x : x < n)
    (nonnegative_y : 0 ≤ y) (reduced_y : y < n) :
    (x + y).fmod n = if x + y - n < 0 then x + y - n + n else x + y - n := by
  split
  · exact fmod_of_shift _ _ n 0 (by lia) (by lia) (by lia)
  · exact fmod_of_shift _ _ n 1 (by lia) (by lia) (by lia)

theorem subtracted_residues (x y n : Int) (nonnegative_x : 0 ≤ x) (reduced_x : x < n)
    (nonnegative_y : 0 ≤ y) (reduced_y : y < n) :
    (x - y).fmod n = if x - y < 0 then x - y + n else x - y := by
  split
  · exact fmod_of_shift _ _ n (-1) (by lia) (by lia) (by lia)
  · exact fmod_of_shift _ _ n 0 (by lia) (by lia) (by lia)

end Vjl.ReducedResidues
