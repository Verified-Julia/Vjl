/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Route
import Vjl.Proof.Logic.Stage.Arithmetic
import Vjl.Proof.Logic.Stage.Cond

open Lean Meta Elab Tactic

namespace Vjl.Logic.Stage

register_option vjl.closeBudget : Nat := {
  defValue := 50000
  descr := "heartbeats (in thousands) one automatic closing attempt may use before it gives up on its goal"
}

register_option vjl.routeBudget : Nat := {
  defValue := 5000
  descr := "heartbeats (in thousands) the shape-directed closer may use on one goal before it gives up"
}

initialize registerTraceClass `vjl.profile

def pruneBeta (f : Expr) (args : Array Expr) : Expr := Id.run do
  let mut f := f
  let mut i := 0
  while i < args.size do
    match f with
    | .lam _ _ b _ =>
      if b.hasLooseBVar 0 then break
      f := b.lowerLooseBVars 1 1
      i := i + 1
    | _ => break
  return mkAppN f (args.extract i args.size)

partial def pruneM (e : Expr) : StateM (Std.HashMap Expr Expr) Expr := do
  if let some r := (← get)[e]? then return r
  let r ← match e with
    | .app .. => do
      let args ← e.getAppArgs.mapM pruneM
      match e.getAppFn with
      | f@(.lam ..) => pure (pruneBeta (← pruneM f) args)
      | f => pure (mkAppN (← pruneM f) args)
    | .lam n t b bi => do pure (.lam n t (← pruneM b) bi)
    | .letE n t v b nd => do
      if b.hasLooseBVar 0 then pure (.letE n t (← pruneM v) (← pruneM b) nd)
      else pruneM (b.lowerLooseBVars 1 1)
    | .mdata d b => do pure (.mdata d (← pruneM b))
    | .proj s i b => do pure (.proj s i (← pruneM b))
    | _ => pure e
  modify (·.insert e r)
  return r

def prune (e : Expr) : Expr := ((pruneM e).run {}).1

def boundedBy [Monad m] [MonadControlT CoreM m] [MonadWithReaderOf Core.Context m] [MonadRuntimeException m]
    [MonadExcept Exception m] [MonadBacktrack σ m] [MonadOptions m] [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (n : Nat) (k : m Bool) : m Bool := do
  let c ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - c.initHeartbeats
  let n := if c.maxHeartbeats == 0 then n else min n (c.maxHeartbeats - used)
  let s ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := max n 1 }) (Core.withCurrHeartbeats k))
    fun e => if e.isRuntime then do restoreState s; return false else throw e

def bounded [Monad m] [MonadControlT CoreM m] [MonadWithReaderOf Core.Context m] [MonadRuntimeException m]
    [MonadExcept Exception m] [MonadBacktrack σ m] [MonadOptions m] [MonadReaderOf Core.Context m] [MonadLiftT BaseIO m]
    (k : m Bool) : m Bool := do
  boundedBy (vjl.closeBudget.get (← getOptions) * 1000) k

def closesWith (g : MVarId) (tac : TSyntax `tactic) : TacticM Bool := bounded do
  let state ← saveState
  let errors := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  try
    let remaining ← Term.withoutErrToSorry <| withoutRecover <| Tactic.run g (evalTactic tac)
    let errors' := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
    if remaining.isEmpty && errors' == errors then return true
  catch _ => pure ()
  state.restore
  return false

partial def splitAnds (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  unless t.isAppOfArity ``And 2 do return [g]
  let a ← mkFreshExprSyntheticOpaqueMVar (t.getArg! 0)
  let b ← mkFreshExprSyntheticOpaqueMVar (t.getArg! 1)
  g.assign (mkApp4 (mkConst ``And.intro) (t.getArg! 0) (t.getArg! 1) a b)
  return (← splitAnds a.mvarId!) ++ (← splitAnds b.mvarId!)

def routeLeaf (g : MVarId) : MetaM Bool := Route.safely <| g.withContext do
  let p ← instantiateMVars (← g.getType)
  let sh ← Route.shape p
  if sh != .none && sh != .closed && (← Route.signGoal? p).isSome then
    if ← Route.signClose g then return true
  match sh with
  | .closed => Route.decideClosed g
  | .ring => do
    if ← Route.grindWith Route.ringCfg g then return true
    Route.nonlinear g
  | .nonlinear => Route.nonlinear g
  | .none => if (← Route.intRel p) && (← Route.hypsNonlinear g) then Route.nonlinear g else return false

def route (E : Closer) (g : MVarId) : MetaM Bool := Route.safely do
  let t ← instantiateMVars (← g.getType)
  let g ← match obl? t with
    | some (_, _, p) => g.replaceTargetDefEq p
    | none => pure g
  let p ← instantiateMVars (← g.getType)
  if (← Route.shape p) == .closed then return ← Route.decideClosed g
  if (Route.nonlinearTerms p).isEmpty && !(← Route.hypsNonlinear g) then return false
  let some g ← simpArithmetic E g | return true
  let (_, g) ← g.intros
  let g ← simpHyps g
  let g ← substData g
  let g ← rangeFacts g
  let g ← g.withContext do
    let fs ← E.lemmas.filterM fun l => do
      let t ← inferType l
      return !t.isForall && !l.hasMVar && (← isProp t)
    assertAll g (← fs.mapM fun l => do return { userName := `this, type := ← inferType l, value := l })
  for g in ← splitAnds g do
    unless ← routeLeaf g do return false
  return true

def fieldGoals (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let p := (← instantiateMVars (← g.getType)).consumeMData
  if p.isAppOfArity ``And 2 then
    let a ← mkFreshExprSyntheticOpaqueMVar (p.getArg! 0)
    let b ← mkFreshExprSyntheticOpaqueMVar (p.getArg! 1)
    g.assign (mkApp4 (mkConst ``And.intro) (p.getArg! 0) (p.getArg! 1) a b)
    return [a.mvarId!, b.mvarId!]
  let some (S, fs) ← propStruct? p | return [g]
  let mut e := mkAppN (mkConst (getStructureCtor (← getEnv) S).name p.getAppFn.constLevels!) p.getAppArgs
  let mut out := #[]
  for _ in fs do
    let .forallE _ ty _ _ ← whnf (← inferType e) | throwError "vjl: unexpected constructor type"
    let m ← mkFreshExprSyntheticOpaqueMVar ty
    out := out.push m.mvarId!
    e := mkApp e m
  g.assign e
  return out.toList

partial def close1Core (E : Closer) (g : MVarId) : MetaM Bool := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let p := match obl? t with
    | some (_, _, p) => p
    | none => t
  let p := p.consumeMData
  if p.isConstOf ``True then
    g.assign (mkConst ``True.intro)
    return true
  let attempt (k : MetaM Unit) : MetaM Bool := do
    let s ← saveState
    try k; return true
    catch _ => s.restore; return false
  if ← attempt (do let g ← g.replaceTargetDefEq p; withReducible g.assumption) then return true
  if ← attempt (do let g ← g.replaceTargetDefEq p; withReducible g.refl) then return true
  if p.isAppOfArity ``IntTy.InRange 2 && (p.getArg! 1).isAppOfArity ``idx 4 then
    if ← attempt (do
        let g ← g.replaceTargetDefEq p
        for bound in ← g.apply (mkConst ``Vjl.inRange_idx) do
          try withReducible bound.assumption
          catch _ => bound.withContext do
            let some h ← proveArith (← bound.getType) | failure
            bound.assign h) then return true
  if p.isAppOfArity ``Eq 3 then
    let lhs := p.getArg! 1
    let rhs := p.getArg! 2
    for (term, other) in [(lhs, rhs), (rhs, lhs)] do
      if let some body ← delta? term then
        if body.headBeta.consumeMData == other.consumeMData then
          g.assign (← mkEqRefl other)
          return true
  if (p.isAppOfArity ``And 2 && !(← arithProp p)) || (← propStruct? p).isSome then
    if ← attempt (do
        let g ← g.replaceTargetDefEq p
        for part in ← fieldGoals g do
          unless ← close1Core E part do failure) then return true
  let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
  if ← attempt (arith E m.mvarId!) then
    g.assign (prune (← instantiateMVars m))
    return true
  let s ← saveState
  let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType)
  if E.route then
    if ← boundedBy (vjl.routeBudget.get (← getOptions) * 1000) (route E m.mvarId!) then
      g.assign (prune (← instantiateMVars m))
      return true
    s.restore
  if p.isAppOfArity ``Or 2 && !(← arithProp p) then
    for (c, side) in [(``Or.inl, p.getArg! 0), (``Or.inr, p.getArg! 1)] do
      let s ← saveState
      let m ← mkFreshExprSyntheticOpaqueMVar side
      if ← close1Core E m.mvarId! then
        g.assign (mkApp3 (mkConst c) (p.getArg! 0) (p.getArg! 1) m)
        return true
      s.restore
  return false

def close1 (E : Closer) (g : MVarId) : MetaM Bool := do
  unless ← isTracingEnabledFor `vjl.profile do return ← bounded (close1Core E g)
  let name ← tagOf g
  let start ← IO.getNumHeartbeats
  let closed ← bounded (close1Core E g)
  let spent := ((← IO.getNumHeartbeats) - start) / 1000
  let status := if closed then "closed" else "open"
  trace[vjl.profile] "{name} close {status}, {spent} heartbeats"
  return closed

register_option vjl.namedGoals : Bool := {
  defValue := true
  descr := "add each goal the automation closes as a theorem named after the goal, so that the kernel checks it on its own"
}

def goalLabel (g : MVarId) : MetaM String := do
  if let some (_, l, _) := obl? (← instantiateMVars (← g.getType)) then
    if let some s ← VC.evalStr l then
      let s := VC.caseLabel s
      unless s.isEmpty do return s
  let n ← tagOf g
  return if n.isEmpty then "goal" else n

def asTheorem (owner : Name) (g : MVarId) (pf : Expr) : MetaM (Except MessageData Expr) := g.withContext do
  let label ← goalLabel g
  let r ← Closure.mkValueTypeClosure (← instantiateMVars (← g.getType)) pf false
  let mut name := Name.mkStr owner label
  let mut k := 1
  while (← getEnv).contains name do
    k := k + 1
    name := Name.mkStr owner s!"{label}#{k}"
  let decl := Declaration.thmDecl { name, levelParams := r.levelParams.toList, type := r.type, value := r.value }
  try
    withOptions (Elab.async.set · false) (addDecl decl)
    return .ok (mkAppN (mkConst name (r.levelArgs.toList)) r.exprArgs)
  catch e =>
    return .error m!"vjl: the kernel rejects the proof of {label}:{indentD e.toMessageData}"

def closeNamed (E : Closer) (g : MVarId) : MetaM Bool := g.withContext do
  if E.owner.isAnonymous || !vjl.namedGoals.get (← getOptions) then return ← close1 E g
  let s ← saveState
  let m ← mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
  unless ← close1 E m.mvarId! do return false
  let pf ← instantiateMVars m
  if pf.hasMVar then
    g.assign pf
    return true
  match ← asTheorem E.owner g pf with
  | .ok e =>
    g.assign e
    return true
  | .error msg =>
    s.restore
    logWarning m!"{msg}\nThe goal stays open."
    return false

def closeParts (E : Closer) (g : MVarId) : MetaM Bool := do
  let s ← saveState
  let present ← presenter.get
  for p in ← splitTarget g do
    unless ← closeNamed E (← present false true p) do
      s.restore
      return false
  return true

def mkCloser (lemmas : Array Expr) (route : Bool := false) (owner : Name := .anonymous) : MetaM Closer := do
  return { ctx := ← mkSimpCtx, procs := #[← Simp.getSimprocs], lemmas, route, owner }

def ownerName : TacticM Name := VC.proofOwner

def elabLemma (l : Syntax) : TermElabM Expr := do
  let e ← Term.elabTerm l none
  Term.synthesizeSyntheticMVarsNoPostponing
  let r ← abstractMVars (← instantiateMVars e)
  let us ← r.paramNames.mapM fun _ => mkFreshLevelMVar
  return r.expr.instantiateLevelParamsArray r.paramNames us

def elabLemmas (ls : Array Syntax) : TacticM (Array Expr) :=
  ls.mapM fun l => withMainContext (elabLemma l)

partial def arithLike (ty : Expr) : MetaM Bool := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``And 2 || ty.isAppOfArity ``Or 2 then
    return (← arithLike (ty.getArg! 0)) && (← arithLike (ty.getArg! 1))
  if ty.isAppOfArity ``Not 1 then return ← arithLike ty.appArg!
  if ty.isAppOfArity ``IntTy.InRange 2 then return true
  Route.arithHyp ty

partial def arithParts (h ty : Expr) : MetaM (Array Hypothesis) := do
  let t := ty.consumeMData
  if t.isAppOfArity ``And 2 && !(← arithLike t) then
    let (a, b) := (t.getArg! 0, t.getArg! 1)
    return (← arithParts (mkApp3 (mkConst ``And.left) a b h) a) ++
      (← arithParts (mkApp3 (mkConst ``And.right) a b h) b)
  return if ← arithLike t then #[{ userName := `this, type := ty, value := h }] else #[]

def splitArith (g : MVarId) : MetaM MVarId := g.withContext do
  let mut hs := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (← isProp ty) && ty.consumeMData.isAppOfArity ``And 2 && !(← arithLike ty) then
      hs := hs ++ (← arithParts d.toExpr ty).map fun h => { h with userName := d.userName }
  assertAll g hs

def focusCore (g : MVarId) (cap : Nat) (always : Array FVarId) (whole := false) : MetaM (MVarId × Bool) :=
    g.withContext do
  let fvs (e : Expr) : MetaM (Array FVarId) := do return (collectFVars {} (← instantiateMVars e)).fvarIds
  let mut vars : Std.HashSet FVarId := (← fvs (← g.getType)).foldl (·.insert ·) {}
  let mut cands : Array (FVarId × Array FVarId) := #[]
  let mut keep : Std.HashSet FVarId := always.foldl (·.insert ·) {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if (← isProp ty) && (← arithLike ty) then
      let fs ← fvs ty
      if fs.isEmpty then keep := keep.insert d.fvarId else cands := cands.push (d.fvarId, fs)
  for h in always do vars := (← fvs (← h.getType)).foldl (·.insert ·) vars
  if whole then
    for (_, fs) in cands do vars := fs.foldl (·.insert ·) vars
  let mut changed := true
  while changed && keep.size < cap do
    changed := false
    for (h, fs) in cands do
      if keep.contains h || !fs.any vars.contains then continue
      keep := keep.insert h
      vars := fs.foldl (·.insert ·) vars
      changed := true
  let mut drop := #[]
  for d in ← getLCtx do
    if !d.isImplementationDetail && !keep.contains d.fvarId && (← isProp d.type) then drop := drop.push d.fvarId
  return (← g.tryClearMany drop, cands.all (keep.contains ·.1))

def focusArith (g : MVarId) (cap : Nat := 64) (always : Array FVarId := #[]) : MetaM MVarId := do
  return (← focusCore (← splitArith g) cap always).1

def toNatFacts (g : MVarId) : MetaM MVarId := g.withContext do
  let mut es := #[← instantiateMVars (← g.getType)]
  for d in ← getLCtx do
    unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
  let mut seen : Array Expr := #[]
  let mut hs : Array Hypothesis := #[]
  for e in es do
    for t in subterms e (fun x => x.isAppOfArity ``Int.toNat 1 && !x.hasLooseBVars) do
      unless seen.contains t do
        seen := seen.push t
        let pf := mkApp (mkConst ``Int.toNat_eq_max) t.appArg!
        hs := hs.push { userName := `this, type := ← inferType pf, value := pf }
  assertAll g hs

syntax (name := liaTac) "vjl_lia" (" [" term,* "]")? : tactic

@[tactic liaTac] def evalLia : Tactic := fun stx => withMainContext do
  let g ← getMainGoal
  let g ← match obl? (← instantiateMVars (← g.getType)) with
    | some (_, _, p) => g.replaceTargetDefEq p
    | none => pure g
  let fs ← elabLemmas (if stx[1].isNone then #[] else stx[1][1].getSepArgs)
  let (given, g) ← g.withContext do
    g.assertHypotheses (← fs.mapM fun f => do return { userName := `this, type := ← inferType f, value := f })
  let g ← splitArith g
  let run (g' : MVarId) : TacticM Unit := do
    replaceMainGoal [← toNatFacts (← rangeFacts g')]
    evalTactic (← `(tactic| lia))
  let s ← saveState
  let (focused, all) ← focusCore g 64 given
  if all then run focused
  else try run focused catch e =>
    s.restore
    let whole ← bounded do
      try run (← focusCore g 64 given (whole := true)).1; pure true catch _ => pure false
    unless whole do throw e

syntax (name := closeTac) "vjl_close2" (" [" term,* "]")? : tactic
syntax (name := arithTac) "vjl_arith" (" [" term,* "]")? : tactic
syntax (name := useTac) "vjl_use2" " [" term,* "]" : tactic
syntax (name := autoTac) "vjl_auto2" (&" keep")? (" [" term,* "]")? : tactic
syntax (name := svcTac) "vjl_svc" : tactic

def lemmaArgs (s : Syntax) : Array Syntax := if s.isNone then #[] else s[1]!.getSepArgs

@[tactic closeTac] def evalClose : Tactic := fun stx => do
  let E ← mkCloser (← elabLemmas (lemmaArgs stx[1])) (route := true) (owner := ← ownerName)
  let g ← getMainGoal
  if ← closeParts E g then replaceMainGoal [] else pure ()

@[tactic arithTac] def evalArith : Tactic := fun stx => withMainContext do
  let fs ← (lemmaArgs stx[1]).mapM fun l => do
    let e ← Term.elabTerm l none
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let g ← getMainGoal
  let g ← if fs.isEmpty then pure g else do
    let hs ← fs.mapM fun e => do return ({ userName := `this, type := ← inferType e, value := e } : Hypothesis)
    pure (← g.assertHypotheses hs).2
  let ok ← boundedBy (vjl.routeBudget.get (← getOptions) * 1000) do
    let (_, g) ← g.intros
    for g in ← splitAnds g do
      unless ← Route.solve g do return false
    return true
  unless ok do throwError "vjl_arith: cannot prove{indentExpr (← g.getType)}"
  replaceMainGoal []

@[tactic useTac] def evalUse : Tactic := fun stx => do
  let ls ← elabLemmas stx[2]!.getSepArgs
  let mut g ← getMainGoal
  for l in ls do g ← useLemma g l
  replaceMainGoal [g]

def svcBase (t : Expr) : Option Name :=
  let t := t.consumeMData
  match t.getAppFn with
  | .const n _ =>
    if n.isStr && n.getString! == "TVC" then some n.getPrefix
    else if n == ``Vjl.VC && t.getAppNumArgs == 4 then
      let s := (t.getArg! 3).consumeMData
      if s.isAppOfArity ``TSpec.toFnSpec 1 then
        match s.appArg!.consumeMData with
        | .const m _ => if m.isStr && m.getString! == "tspec" then some m.getPrefix else none
        | _ => none
      else none
    else none
  | _ => none

def svc (g : MVarId) : MetaM MVarId := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let some b := svcBase t | return g
  let some _ := (← getEnv).find? (b ++ `of_svc) | return g
  let [g'] ← g.apply (← mkConstWithFreshMVarLevels (b ++ `of_svc))
    | throwError "vjl_svc: unexpected goals"
  return g'

@[tactic svcTac] def evalSvc : Tactic := fun _ => do
  replaceMainGoal [← svc (← getMainGoal)]

def recovering (k : TacticM α) (fallback : α) (outcome : MessageData) : TacticM α := do
  let s ← saveState
  tryCatchRuntimeEx k fun e => do
    if e.isMaxHeartbeat || e.isInterrupt then throw e
    s.restore
    logWarning m!"{outcome}, because the automation failed:{indentD e.toMessageData}"
    return fallback

@[tactic autoTac] def evalAuto : Tactic := fun stx => do
  let E ← mkCloser (← elabLemmas (lemmaArgs stx[2])) (owner := ← ownerName)
  let g ← svc (← getMainGoal)
  let gs ← VC.vc g
  let mut out := #[]
  let mut closed := #[]
  for g in gs do
    if stx[1].isNone then
      let parts ← recovering (unfold g) [g]
        m!"vjl_auto2 left {← g.getTag} whole, so its parts have no `case` tags"
      for g' in parts do
        let ok ← recovering (closeNamed E g') false m!"vjl_auto2 left {← g'.getTag} open"
        if ok then closed := closed.push (← g'.getTag) else out := out.push g'
    else
      let ok ← recovering (closeParts E g) false m!"vjl_auto2 left {← g.getTag} open"
      if ok then closed := closed.push (← g.getTag) else out := out.push g
  VC.noteClosed E.owner closed
  replaceMainGoal out.toList

@[tactic Lean.Parser.Tactic.case] def namedCase : Tactic := fun stx => do
  if (← IO.getEnv "VJL_CASE_MAP").isSome || !vjl.namedGoals.get (← getOptions) then throwUnsupportedSyntax
  let args := stx[1].getSepArgs
  unless args.size == 1 do throwUnsupportedSyntax
  let tag := args[0]![0][0]
  unless tag.isIdent do throwUnsupportedSyntax
  let gs ← getUnsolvedGoals
  let some g ← VC.findCase? gs tag.getId.eraseMacroScopes | throwUnsupportedSyntax
  unless (obl? (← instantiateMVars (← g.getType))).isSome do throwUnsupportedSyntax
  let g' ← g.withContext do mkFreshExprSyntheticOpaqueMVar (← g.getType) (← g.getTag)
  setGoals (gs.map fun x => if x == g then g'.mvarId! else x)
  Term.withoutTacticIncrementality true (evalCase stx)
  let pf ← instantiateMVars g'
  if pf.hasMVar || pf.hasSorry then
    g.assign pf
    return
  match ← asTheorem (← ownerName) g pf with
  | .ok e => g.assign e
  | .error msg =>
    logErrorAt tag msg
    g.admit

end Vjl.Logic.Stage
