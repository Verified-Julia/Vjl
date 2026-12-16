/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.IndexedScan
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace IndexedScan

vjl_spec contains_negative ensures result = xs.any (fun x => decide (x < 0))

vjl_scan_loop contains_negative.loop1 over xs at cursor
  invariant fun seen => found = seen.any (fun x => decide (x < 0))

vjl_program

theorem contains_negative.proof : contains_negative.Obligations := by vjl_scan

set_option vjl.closeBudget 0 in
example : contains_negative.Obligations := by
  fail_if_success solve | vjl_scan
  exact contains_negative.proof

private theorem negative_contract (xs : List Int) : contains_negative.ensures xs (xs.any (fun x => decide (x < 0))) := by
  have entries : (irange 1 xs.length).map (fun i => xs⟦i⟧) = xs := by simpa using map_eachindex xs id
  have any : xs.any (fun x => decide (x < 0)) = true ↔ ∃ i ∈ irange 1 xs.length, xs⟦i⟧ < 0 := by
    conv => lhs; rw [← entries]
    simp [List.any_eq_true]
  exact (Contract.Outcome.eq_decision ..).mpr any

theorem verified : Claims := by vjl_verify for contains_negative [negative_contract]

end IndexedScan
