/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean
import Vjl

open Lean Elab Term Vjl

elab "constructorNames% " owner:ident : term => do
  let names := (← getConstInfoInduct (← realizeGlobalConstNoOverloadWithInfo owner)).ctors
  return toExpr (names.map Name.getString!).toArray

private def operationNames (p : PrimTag) : List String :=
  let tag := (constructorNames% PrimTag)[p.ctorIdx]!
  tag :: match p with
    | .dict op .. => [tag ++ "." ++ (constructorNames% DictOp)[op.ctorIdx]!]
    | .bit1 op .. => [tag ++ "." ++ (constructorNames% BitFn)[op.ctorIdx]!]
    | .bit2 op .. => [tag ++ "." ++ (constructorNames% BitOp)[op.ctorIdx]!]
    | .checked _ _ inner | .swap inner => operationNames inner
    | _ => []

def programOperations (p : Program) : List String :=
  (p.fns.flatMap fun fn => fn.code.flatMap fun
    | .set _ (.prim op _) => operationNames op
    | _ => []).eraseDups
