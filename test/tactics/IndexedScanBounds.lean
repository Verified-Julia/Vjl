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
  invariant fun seen => found = seen.any (fun x => decide (x < 0)) ∧ cursor < xs.length

vjl_program

example : contains_negative.Obligations ∨ True := by
  fail_if_success solve | left; vjl_scan
  exact Or.inr trivial

end IndexedScan
