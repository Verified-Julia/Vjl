/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Swap
import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic
set_option Elab.async false
namespace Swap
vjl_spec swap!
  requires 1 ≤ i ∧ i ≤ v.length ∧ 1 ≤ j ∧ j ≤ v.length
  ensures v.length = old_v.length ∧ v⟦i⟧ = old_v⟦j⟧ ∧ v⟦j⟧ = old_v⟦i⟧ ∧
    ∀ k ∈ irange 1 v.length, k = i ∨ k = j ∨ v⟦k⟧ = old_v⟦k⟧
vjl_program
set_option profiler true in
theorem swap_vc : VC prog tannot.toAnnot 0 swap!.tspec.toFnSpec := by
  vjl_auto2
end Swap
