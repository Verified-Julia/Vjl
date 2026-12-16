/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean.Elab.Command
import Vjl.Proof.Logic.Prog

open Lean Meta Elab Command Term

namespace Vjl.Logic.Reify

partial def listElems (e : Expr) : MetaM (List Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``List.nil 1 then return []
  if e.isAppOfArity ``List.cons 3 then
    return e.getArg! 1 :: (← listElems (e.getArg! 2))
  let e' ← whnfD e
  if e' == e then throwError "vjl_reify: not a list literal{indentExpr e}"
  listElems e'

def mkList (ty : Expr) (xs : List Expr) : MetaM Expr := do
  let u ← getDecLevel ty
  return xs.foldr (fun x acc => mkApp3 (.const ``List.cons [u]) ty x acc) (mkApp (.const ``List.nil [u]) ty)

def lineLabel (n : Nat) : String := if n == 0 then "" else s!"@L{n}"

def fn (f : Expr) (lines : Option (List Nat)) : MetaM Expr := do
  let f ← whnfD f
  unless f.isAppOfArity ``Fn.mk 2 do throwError "vjl_reify: not a function literal{indentExpr f}"
  let ls := (lines.getD []).map fun n => mkStrLit (lineLabel n)
  return mkApp3 (mkConst ``RFn.mk) (f.getArg! 0) (f.getArg! 1)
    (← mkList (mkConst ``String) ls)

def program (ext : Array Expr) (P : Expr) (lines : Nat → Option (List Nat) := fun _ => none) : MetaM Expr := do
  let P ← whnfD P
  unless P.isAppOfArity ``Program.mk 3 do throwError "vjl_reify: not a program literal{indentExpr P}"
  unless (← listElems (P.getArg! 1)).toArray == ext do throwError "vjl_reify: unexpected external slots"
  let fs ← (← listElems (P.getArg! 0)).toArray.mapIdxM fun i f => fn f (lines i)
  return mkApp2 (mkConst ``RProg.mk) (← mkList (mkConst ``RFn) fs.toList) (P.getArg! 2)

elab "vjl_reify " id:ident " := " t:term : command => liftTermElabM do
  let P ← elabTerm t none
  synthesizeSyntheticMVarsNoPostponing
  let P ← instantiateMVars P
  let name := (← getCurrNamespace) ++ id.getId
  lambdaTelescope P fun xs body => do
    let R ← program xs body
    if R.hasFVar then throwError "vjl_reify: the program depends on its parameters outside primitives"
    addAndCompile <| .defnDecl
      { name := name, levelParams := [], type := mkConst ``RProg, value := R,
        hints := ReducibilityHints.abbrev, safety := DefinitionSafety.safe }
    let extL ← mkList (mkConst ``Library) xs.toList
    let den := mkApp3 (mkConst ``RProg.Denotes) (mkConst name) extL body
    let lhs := mkApp2 (mkConst ``RProg.denote) extL (mkConst name)
    let pf := mkApp4 (mkConst ``And.intro) (← mkEq lhs body)
      (← mkEq (mkApp (mkConst ``RProg.wfB) (mkConst name)) (mkConst ``Bool.true))
      (← mkEqRefl body) (← mkEqRefl (mkConst ``Bool.true))
    let ty ← mkForallFVars xs den
    let val ← mkLambdaFVars xs pf
    addDecl <| .thmDecl { name := name ++ `denotes, levelParams := [], type := ty, value := val }

end Vjl.Logic.Reify
