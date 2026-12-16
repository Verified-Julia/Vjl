/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.LibraryKeywords
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace LibraryKeywords

vjl_program

theorem verified : Claims := by
  vjl_verify
  case «choose.entry.post(res)» => cases selected <;> simp_all [Obl]

end LibraryKeywords
