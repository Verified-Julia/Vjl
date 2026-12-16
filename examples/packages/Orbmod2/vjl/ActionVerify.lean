/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Invariants

open Vjl Vjl.Logic

namespace Orbmod2.Algorithm

theorem _parity_popcnt_mod2__u64__inbounds.proof :
    _parity_popcnt_mod2__u64__inbounds.Obligations := by
  vjl_auto2 keep
  case «_parity_popcnt_mod2__u64__inbounds.entry.post(1)» =>
    rename_i nonzero
    rw [machine_population_parity (x := x) (by assumption)] at nonzero
    exact ((populationParity_cases x).resolve_left nonzero).symm
  case «_parity_popcnt_mod2__u64__inbounds.entry.post(0)» =>
    rename_i zero
    rw [machine_population_parity (x := x) (by assumption)] at zero
    exact (Classical.not_not.mp zero).symm

theorem _matact_mod2__vec_u64__i64__u64__i64__inbounds.proof :
    _matact_mod2__vec_u64__i64__u64__i64__inbounds.Obligations := by
  vjl_auto2
  case «_matact_mod2__vec_u64__i64__u64__i64__inbounds.entry.post(0)» =>
    have := Int.le_max_left (n-1) (-1)
    rw [show n = 0 by lia]
    rfl
  case «_matact_mod2__vec_u64__i64__u64__i64__inbounds.entry.inv.loop1.value» => rfl
  all_goals
    rw [value, ‹res = _›]
    have cell := Vjl.inRange_idx (t := .u64) (xs := M) (i := offset + i_next.1) ‹_› (by lia) (by lia)
    rw [product_step ‹_› cell lower (by lia)]
    congr 1
    lia

end Orbmod2.Algorithm
