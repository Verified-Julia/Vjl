/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace Nemo

macro "zz_divrem_realizable" : tactic =>
  `(tactic|
    (intro _ heap admitted
     obtain ⟨a, b, arguments, valid_a, valid_b, nonzero⟩ := admitted
     subst arguments
     first
       | (refine ⟨_, heap, a, b, (a.tdiv b, a.tmod b), rfl, valid_a, valid_b, rfl, ?_, Frame.refl .., ?_⟩
          all_goals first
            | exact trivial
            | exact ⟨trivial, trivial⟩
            | (simp_all [vjl_simp] <;> trivial))
       | (refine ⟨_, heap, a, b, (a.fdiv b, a.fmod b), rfl, valid_a, valid_b, rfl, ?_, Frame.refl .., ?_⟩
          all_goals first
            | exact trivial
            | exact ⟨trivial, trivial⟩
            | (simp_all [vjl_simp] <;> trivial))))

end Nemo
