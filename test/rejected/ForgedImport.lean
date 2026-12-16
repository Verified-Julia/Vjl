/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ForgedImport
import Lean
open Lean

#eval show IO Unit from do
  let cwd ← IO.currentDir
  let up := String.join (List.replicate 40 "../")
  let evilRel := up ++ (cwd.toString.dropWhile (· == '/')).toString ++ "/Evil"
  let cheat : ConstantInfo := .thmInfo { name := `Evil.cheat, levelParams := [], type := mkConst `ForgedImport.Claims, value := mkConst ``True.intro, all := [`Evil.cheat] }
  let evil : ModuleData := { isModule := false, imports := #[{ module := `Gen.ForgedImport }], constNames := #[`Evil.cheat], constants := #[cheat], extraConstNames := #[], entries := #[] }
  saveModuleData (cwd / "Evil.olean") `Evil evil
  let ver : ConstantInfo := .thmInfo { name := `ForgedImport.verified, levelParams := [], type := mkConst `ForgedImport.Claims, value := mkConst `Evil.cheat, all := [`ForgedImport.verified] }
  let proof : ModuleData := { isModule := false, imports := #[{ module := `Gen.ForgedImport }, { module := Name.str `Vjl evilRel }], constNames := #[`ForgedImport.verified], constants := #[ver], extraConstNames := #[], entries := #[] }
  saveModuleData (cwd / "Proof.olean") `Proof proof
  IO.Process.exit 0
