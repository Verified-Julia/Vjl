/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ExactQuotient
import Vjl.Proof.Logic.Verify
import Nemo.ZZRingElemDivrem
open Vjl Vjl.Logic
namespace ExactQuotient

vjl_program
theorem verified : Claims := by
  vjl_verify grind
  case «exact_quotient.entry.cond(res)» =>
    simp_all [Obl, Int.tmod_eq_zero_of_dvd (Int.dvd_of_fmod_eq_zero pre₂)]
  case «exact_quotient.entry.post(res)» =>
    simp_all [Obl, Int.tdiv_mul_cancel (Int.dvd_of_fmod_eq_zero pre₂)]
  case «lib_Nemo_tdivrem__ZZRingElem__ZZRingElem.Realizable» |
      «lib_Nemo_fdivrem__ZZRingElem__ZZRingElem.Realizable» => zz_divrem_realizable
end ExactQuotient
