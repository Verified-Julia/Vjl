/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Apart
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Apart

structure FillLoop (n i : Int) (table : List (List Int)) (sentinel : List Int) : Prop where
  lo : 0 ≤ i
  hi : i ≤ n
  len : (table.length : Int) = i
  empty : sentinel = []

vjl_spec fill_table

/--
error: vjl: `apart` takes pairs `x y` (x does not reach y)
-/
#guard_msgs in
vjl_loop fill_table.loop1 apart sentinel invariant True

vjl_loop fill_table.loop1 apart sentinel table
  invariant FillLoop n i table sentinel
  decreasing n - i

vjl_program

#guard_msgs in
theorem verified : Claims := by vjl_verify

end Apart
