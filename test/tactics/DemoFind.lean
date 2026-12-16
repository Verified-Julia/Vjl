/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Find
import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic

set_option Elab.async false

namespace Find

structure FindLoop (v : List Int) (x i : Int) (it : Int × Int × Unit) (st : Int) : Prop where
  state : i = st
  lo : it.1 ≤ i
  hi : i ≤ it.2.1
  first : it.1 = 1
  last : it.2.1 = v.length
  seen : ∀ k ∈ irange 1 (i - 1), v⟦k⟧ ≠ x

vjl_spec find
  ensures (result = 0 ∧ ∀ k ∈ irange 1 v.length, v⟦k⟧ ≠ x) ∨
    (1 ≤ result ∧ result ≤ v.length ∧ v⟦result⟧ = x)

vjl_loop find.loop1
  invariant FindLoop v x i i_iter i_state
  decreasing (v.length : Int) - i

vjl_program

set_option profiler true in
theorem find_vc : VC prog tannot.toAnnot 0 find.tspec.toFnSpec := by
  vjl_auto2

end Find
