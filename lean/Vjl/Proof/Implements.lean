/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Spec

namespace Vjl

syntax "vjl_implements " ident ident : tactic

macro_rules
  | `(tactic| vjl_implements $s:ident $lib:ident) => `(tactic| (
      intro args heap pre
      simp only [$lib:ident, List.cons.injEq, eq_self_iff_true, true_and] at pre
      refine ⟨?_, fun v heap' post => ?_⟩
      · simp only [$s:ident, List.cons.injEq, eq_self_iff_true, true_and]
        with_unfolding_all exact pre
      · simp only [$s:ident, List.cons.injEq, eq_self_iff_true, true_and] at post
        simp only [$lib:ident, List.cons.injEq, eq_self_iff_true, true_and]
        with_unfolding_all exact post))

end Vjl
