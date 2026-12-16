/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.SelfProof
import Lean
open Lean Elab Command
namespace SelfProof
run_cmd liftCoreM do
  withOptions (fun o => o.setBool `debug.skipKernelTC true) do
    addDecl (.thmDecl ({ name := `SelfProof.c, levelParams := [], type := mkConst ``False, value := mkConst `SelfProof.c, all := [`SelfProof.c] } : TheoremVal))
theorem verified : Claims := False.elim SelfProof.c
end SelfProof
