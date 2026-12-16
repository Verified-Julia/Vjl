/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.RoundedArithmetic
import Vjl.Proof.Float64
import Vjl.Proof.Logic.Verify

open Vjl

namespace RoundedArithmetic

vjl_program

theorem verified : Claims := by
  vjl_verify
  case «add_half_ulp.entry.post(x)» =>
    have input := Binary64.eq_of_isequal_of_notNaN (y := Binary64.ofBits 0x3ff0000000000000) pre (by decide)
    subst_vars
    decide
  all_goals simp_all [Logic.Obl, Contract.present]

end RoundedArithmetic
