/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gamma64.DomainModel
import Binary64.Round.Accuracy

namespace Gamma64

open Vjl GammaUnit

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 4096 in
theorem dyadic_guarantee {n d : Int} (hd : 0 < d) (hd' : d ≤ 2^1074)
    (regular : 0 < n.fdiv d ∨ 0 < n-n.fdiv d*d) :
    Accuracy (Real.Gamma (fraction n d)) (fromDyadic n d) := by
  apply dyadic_accuracy hd hd' regular
  let k := n.fdiv d
  let p := n-k*d
  let r := reducedRatio k p d
  change -512 ≤ k → k ≤ 171 → Accuracy (Real.Gamma (fraction n d)) (Binary64.Round.rounded r.1 r.2)
  intro _ _
  have hp := remainder_bounds n d hd
  have split := split_value n d hd
  have nonpole := reduced_nonpole hp.1 hp.2 regular
  obtain ⟨den, approximation⟩ := reduced_accuracy hp.1 hp.2 regular
  rw [split] at nonpole approximation
  exact accurate_round (Real.Gamma_ne_zero nonpole) approximation (Binary64.Round.rounded_bound r.1 r.2 den)

end Gamma64
