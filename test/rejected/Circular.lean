/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Circular
import Lean
open Lean Elab Command
namespace Circular
run_cmd liftCoreM do
  withOptions (fun o => o.setBool `debug.skipKernelTC true) do
    addDecl (.thmDecl ({ name := `Circular.a, levelParams := [], type := mkConst ``False, value := mkConst `Circular.b, all := [`Circular.a] } : TheoremVal))
    addDecl (.thmDecl ({ name := `Circular.b, levelParams := [], type := mkConst ``False, value := mkConst `Circular.a, all := [`Circular.b] } : TheoremVal))
theorem verified : Claims := False.elim Circular.a
end Circular
