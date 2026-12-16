/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Spec

namespace Vjl.Logic

structure LoopHint where
  name : String
  pc : Nat
  line : Nat := 0
  phase : Nat := 0
  handlers : List Nat := []
  live : List (Nat × String × Live)

structure FnHint where
  name : String
  id : Nat
  nvars : Nat
  params : List (String × Ty)
  ret : Ty
  mods : List Nat := []
  loops : List LoopHint := []
  lines : List Nat := []
  math : List Nat := []
  olds : List Nat := []
  globals : Nat := 0
  gparams : List (String × Ty) := []
  nest : List (Nat × List Nat) := []

end Vjl.Logic
