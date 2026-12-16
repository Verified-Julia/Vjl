/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.CodeProof
import ReedSolomon.FieldExecution
import ReedSolomon.LocatorExecution
import ReedSolomon.Forney
import ReedSolomon.GaussianProof
import ReedSolomon.PGZProof
import ReedSolomon.VandermondeProof
import ReedSolomon.Decoders

namespace ReedSolomon

theorem verified : Claims := by vjl_verify

end ReedSolomon
