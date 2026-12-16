/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean.Elab.Tactic.Rewrite
import Vjl.Proof.Logic.Stage.Facts

open Lean Meta Elab Tactic Command

namespace Vjl.Logic.Stage

def findIte (c e : Expr) : MetaM (Option Expr) := do
  let xs := subterms e fun x => (x.isAppOfArity ``ite 5 || x.isAppOfArity ``dite 5) && !x.hasLooseBVars
  for x in xs do
    if ← withReducible (isDefEq (x.getArg! 1) c) then return some x
  for x in xs do
    let s ← saveState
    let ok ← tryCatchRuntimeEx
      (withTheReader Core.Context (fun ctx => { ctx with maxRecDepth := min ctx.maxRecDepth (ctx.currRecDepth + 1024) })
        (isDefEq (x.getArg! 1) c))
      fun ex => if ex.isRuntime then do s.restore; return false else throw ex
    if ok then return some x
    s.restore
  return none

syntax (name := ifTac) "vjl_if " term : tactic

@[tactic ifTac] def evalIf : Tactic := fun stx => withMainContext do
  let h ← Term.elabTerm stx[1] none
  Term.synthesizeSyntheticMVarsNoPostponing
  let h ← instantiateMVars h
  let ht ← whnfR (← instantiateMVars (← inferType h))
  let (c, pos) := if ht.isAppOfArity ``Not 1 then (ht.appArg!, false) else (ht, true)
  let g ← getMainGoal
  let target ← instantiateMVars (← g.getType)
  let some x ← findIte c target | throwError "vjl_if: the goal has no `if` on{indentExpr c}"
  let lem := if x.isAppOfArity ``ite 5 then (if pos then ``if_pos else ``if_neg)
    else (if pos then ``dif_pos else ``dif_neg)
  let eq ← mkAppOptM lem #[x.getArg! 1, x.getArg! 2, h, x.getArg! 0, x.getArg! 3, x.getArg! 4]
  let r ← g.rewrite target eq
  let g' ← g.replaceTargetEq r.eNew r.eqProof
  let closed ← try withReducible g'.refl; pure true catch _ => pure false
  replaceMainGoal ((if closed then [] else [g']) ++ r.mvarIds)

syntax (name := specCases) "vjl_spec_cases " ident : command

@[command_elab specCases] def elabSpecCases : CommandElab := fun stx => liftTermElabM do
  let n ← realizeGlobalConstNoOverloadWithInfo stx[1]
  let ci ← getConstInfo n
  let us := ci.levelParams.map mkLevelParam
  let some eqn ← getUnfoldEqnFor? n (nonRec := true) | throwError "vjl_spec_cases: {n} has no unfolding equation"
  forallTelescope (← inferType (mkConst eqn us)) fun xs eqT => do
    let some (_, lhs, rhs) := eqT.eq? | throwError "vjl_spec_cases: unexpected equation for {n}"
    let rhs := rhs.consumeMData
    unless rhs.isAppOfArity ``ite 5 do throwError "vjl_spec_cases: the body of {n} is not an `if`"
    let unfold := mkAppN (mkConst eqn us) xs
    for (suffix, cond, lem, val) in [(`if_pos, rhs.getArg! 1, ``if_pos, rhs.getArg! 3),
        (`if_neg, mkNot (rhs.getArg! 1), ``if_neg, rhs.getArg! 4)] do
      withLocalDeclD `h cond fun hc => do
        let step ← mkAppOptM lem #[rhs.getArg! 1, rhs.getArg! 2, hc, rhs.getArg! 0, rhs.getArg! 3, rhs.getArg! 4]
        let pf ← mkEqTrans unfold step
        let ty ← mkForallFVars (xs.push hc) (← mkEq lhs val)
        let value ← mkLambdaFVars (xs.push hc) pf
        addDecl (.thmDecl { name := n ++ suffix, levelParams := ci.levelParams, type := ty, value })

end Vjl.Logic.Stage
