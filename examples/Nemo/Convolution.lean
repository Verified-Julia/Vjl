/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Convolution
import Vjl.Proof.Logic.Verify

open Convolution.Specs renaming polymul → specPolymul
open Convolution.Specs renaming trim → specTrim
open Vjl Vjl.Logic

namespace Convolution

private theorem trim_length (p : List Int) : (specTrim p).length ≤ p.length := by
  rw [specTrim]
  split
  · exact Nat.le_refl _
  · have nonempty : p ≠ [] := by intro h; simp_all
    have shorter : (Vjl.slice p 1 ((p.length : Int) - 1)).length < p.length := by simpa using nonempty
    exact Nat.le_trans (trim_length _) (Nat.le_of_lt shorter)
termination_by p.length
decreasing_by exact shorter

private theorem polymul_length (p q : List Int) : (specPolymul p q).length ≤ p.length + q.length - 1 := by
  rw [specPolymul]; split <;> simp <;> lia

vjl_program

theorem verified : Claims := by
  vjl_verify grind [trim_length, polymul_length]

end Convolution
