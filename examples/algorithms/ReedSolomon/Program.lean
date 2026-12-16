/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.CodeSpecs
import ReedSolomon.PGZSpecs
import ReedSolomon.ForneySpecs
import ReedSolomon.VandermondeSpecs

open Vjl Vjl.Logic

namespace ReedSolomon

vjl_spec rs_pgz
vjl_spec rs_berlekamp_massey
vjl_spec rs_sugiyama
vjl_spec rs_forney

vjl_program

end ReedSolomon
