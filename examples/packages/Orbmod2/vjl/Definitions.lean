/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.ReachDefined

open Vjl Vjl.Logic
open Orbmod2.Algorithm.Specs renaming matrix_encoding → Encoded

namespace Orbmod2.Algorithm

private theorem square_defined {g : List Int} (encoded : Encoded g) (n : Int) :
    Specs.square_generator.d g n := by
  have len := MatrixEncoding.hasDimensions encoded
  refine ⟨by lia, fun ⟨_, rows⟩ => ⟨by lia, fun _ => ⟨rows ▸ (MatrixEncoding.rows encoded).1, ?_⟩⟩⟩
  intro x _ _ y _ _
  exact ⟨row_image_defined encoded x, row_image_defined encoded y⟩

private theorem domain_defined (gens : List (List Int)) (n : Int) (lo : 0 ≤ n)
    (valid : ∀ i ∈ irange 1 gens.length, Encoded gens⟦i⟧) :
    Specs.orbit_dimension.d gens n := by
  intro _ _
  refine ⟨fun i hi _ => square_defined (valid i hi) n, fun _ => ⟨⟨lo, ?_⟩, fun _ => ?_⟩⟩
  · intro _ rep _ x _ _
    exact reaches_defined_encoded valid rep x _
  · intro _ _ rep _ _ x _
    exact reaches_defined_encoded valid rep x _

theorem orbmod2.Defined.proof : orbmod2.Defined := by
  intro _ _ _ gens _ _ nonempty valid
  have idx : 1 ≤ (1 : Int) ∧ (1 : Int) ≤ gens.length := by lia
  have encoded := valid 1 (mem_irange.mpr idx)
  have len := MatrixEncoding.hasDimensions encoded
  exact ⟨by lia, fun _ => domain_defined gens _ (MatrixEncoding.rows encoded).1 valid⟩

theorem orbmod2.Satisfiable.proof : orbmod2.Satisfiable := by
  have accepts : orbmod2.requires () [[0, 0]] := by
    change Specs.orbit_input [[0, 0]]
    decide
  have stored : ∀ x ∈ [[0, 0]], (View.list View.big).ok x := by
    intro x hx
    obtain rfl := List.mem_singleton.mp hx
    exact ⟨fun _ _ => trivial, by decide⟩
  exact ⟨_, _, (), 0, [[0, 0]], rfl, trivial,
    Verify.isVec_alloc (h := []) stored (by decide), accepts⟩

end Orbmod2.Algorithm
