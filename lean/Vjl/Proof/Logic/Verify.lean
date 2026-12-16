/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.PowMod
import Vjl.Proof.Logic.Stage.Scan
import Vjl.Proof.Logic.Stage.Witness
import Vjl.Proof.Logic.Model

open Lean Meta Elab Tactic

namespace Vjl.Logic.Verify

partial def conjuncts (e : Expr) : MetaM (List Expr) := do
  let e ← whnfR e
  if e.isAppOfArity ``And 2 then return e.getArg! 0 :: (← conjuncts (e.getArg! 1))
  return [e]

partial def andProof (ps : List (Expr × Expr)) : Expr :=
  match ps with
  | [] => mkConst ``True.intro
  | [(_, p)] => p
  | (t, p) :: rest =>
    let ts := rest.map (·.1)
    let rhs := ts.dropLast.foldr (fun a acc => mkApp2 (mkConst ``And) a acc) ts.getLast!
    mkApp4 (mkConst ``And.intro) t rhs p (andProof rest)

def unfoldConst (e : Expr) : MetaM Expr := do
  let e := e.consumeMData
  match ← unfoldDefinition? e with
  | some e' => return e'.headBeta
  | none => throwError "vjl_verify: cannot unfold {e}"

def leaf (ty : Expr) (tag : String) : MetaM MVarId := do
  let m ← mkFreshExprSyntheticOpaqueMVar ty (Name.mkSimple tag)
  return m.mvarId!

def hintedClaim (g : MVarId) (ls : Array Syntax) : TacticM Bool := do
  let t ← instantiateMVars (← g.getType)
  let .const c _ := t.consumeMData | return false
  let .str base s := c | return false
  let hint := base ++ (if s == "Satisfiable" then `witness else if s == "Realizable" then `realize else `none)
  let some (.defnInfo d) := (← getEnv).find? hint | return false
  let .lit (.strVal text) := d.value.consumeMData | return false
  let names := ls.toList.map fun l => (l.reprint.getD "").replace "\n" " "
  let text := if ls.isEmpty then text else
    text.replace "vjl_witness" ("vjl_witness [" ++ ", ".intercalate names ++ "]")
  let some stx := (Parser.runParserCategory (← getEnv) `term text).toOption | return false
  let s ← saveState
  let errs0 := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
  try
    let e ← g.withContext <| Term.withSynthesize <| Term.elabTermEnsuringType stx t
    let e ← instantiateMVars e
    let errs1 := (← Core.getMessageLog).toList.filter (·.severity == .error) |>.length
    if errs1 > errs0 || e.hasExprMVar || e.hasSyntheticSorry then
      s.restore
      return false
    g.assign e
    return true
  catch _ =>
    s.restore
    return false

def sideClaim (g : MVarId) (ls : Array Syntax) (lemmas : Array Expr) : TacticM Bool := do
  if ← g.withContext do
      let t ← g.getType
      if let .const c _ := t.consumeMData then
        if let some proof := (← getEnv).find? (c ++ `proof) then
          if ← isDefEq proof.type t then
            g.assign (mkConst proof.name)
            return true
      for d in ← getLCtx do
        if !d.isImplementationDetail && (← isDefEq d.type t) then
          g.assign d.toExpr
          return true
      return false then return true
  if ← hintedClaim g ls then return true
  let t ← instantiateMVars (← g.getType)
  let .const c _ := t.consumeMData | return false
  unless c.isStr && c.getString! == "Defined" do return false
  let s ← saveState
  try
    let m ← mkFreshExprSyntheticOpaqueMVar (← unfoldConst t)
    if ← g.withContext (witness m.mvarId! lemmas 8) then
      g.assign m
      return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

def givenSVC (ns : Name) (a : Expr) : MetaM (Option Expr) := do
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.consumeMData.isAppOfArity ``SVC 3 then
      let s ← saveState
      if ← isDefEq ty a then return some d.toExpr
      s.restore
  let spec ← whnfD (mkApp2 (mkConst ``specOf) (a.getArg! 1) (a.getArg! 2))
  if spec.isAppOfArity ``Option.some 2 then
    if let .const (.str base "tspec") _ := spec.appArg!.consumeMData then
      unless ns.isPrefixOf base do return none
      for field in [`proof, `svc] do
        let n := base ++ field
        if let some ci := (← getEnv).find? n then
          if ← isDefEq ci.type a then return some (mkConst n)
      if let some adapter := (← getEnv).find? (base ++ `of_segments) then
        return ← forallTelescope adapter.type fun segments _ => do
          let mut pf := mkConst adapter.name
          for segment in segments do
            let n := base ++ (← segment.fvarId!.getDecl).userName ++ `proof
            let some ci := (← getEnv).find? n | return none
            unless ← isDefEq ci.type (← inferType segment) do return none
            pf := mkApp pf (mkConst n)
          return some pf
  return none

partial def svcGo (ns : Name) (E : Stage.Closer) (extra : Array (Nat × Array Expr)) (t : Expr) :
    MetaM (Expr × Array MVarId) := do
  let t ← whnfD t
  if t.isConstOf ``True then return (mkConst ``True.intro, #[])
  unless t.isAppOfArity ``And 2 do throwError "vjl_verify: unexpected {t}"
  let a := t.getArg! 0
  let b := t.getArg! 1
  let i := (← (evalNat (a.getArg! 2)).run).getD 0
  let mut open_ : Array MVarId := #[]
  let pa ← match ← givenSVC ns a with
    | some pf => pure pf
    | none =>
      let m ← mkFreshExprSyntheticOpaqueMVar a
      let E' := match extra.find? (·.1 == i) with
        | some (_, ls) => { E with lemmas := E.lemmas ++ ls }
        | none => E
      let mut closed := #[]
      for g in ← VC.vc m.mvarId! do
        for g' in ← Stage.unfold g do
          if ← Stage.closeNamed E' g' then closed := closed.push (← g'.getTag) else open_ := open_.push g'
      VC.noteClosed E.owner closed
      pure m
  let (pb, gs) ← svcGo ns E extra b
  return (mkApp4 (mkConst ``And.intro) a b pa pb, open_ ++ gs)

def svcGoals (ns : Name) (R A : Expr) (ls : Array Expr) (extra : Array (Nat × Array Expr)) (route : Bool := false)
    (owner : Name := .anonymous) : MetaM (Expr × Array MVarId) := do
  let E ← Stage.mkCloser ls route owner
  svcGo ns E extra (mkApp4 (mkConst ``AllSVC) R A (mkApp (mkConst ``TAnnot.specs) A) (mkRawNatLit 0))

def libsProof (A : Expr) (exts hyps : Array Expr) (libSpecs : Array Expr) : MetaM (Expr × Array MVarId) := do
  let libs ← Cmd.elems (← whnfD (mkApp (mkConst ``TAnnot.libs) A))
  let mut pf : Expr := mkApp (mkConst ``LibsOk.nil) (← Cmd.listOf (mkConst ``Library) #[])
  let mut goals : Array MVarId := #[]
  let mut items : Array Expr := #[]
  for k in [0:exts.size] do
    let s := libs[k]!
    let e := exts[k]!
    if s.isConstOf ``TSpec.unknown then
      items := items.push (mkApp (mkConst ``LibSpec.unknown) e)
    else
      let sF := mkApp (mkConst ``TSpec.toFnSpec) s
      let gen := libSpecs[k]!
      let preTy ← mkForallFVars #[] (← withLocalDeclD `args (← mkAppM ``List #[mkConst ``Value]) fun args =>
        withLocalDeclD `h (mkConst ``Heap) fun h => do
          mkForallFVars #[args, h] (← mkArrow (mkApp2 (mkApp (mkConst ``FnSpec.pre) sF) args h)
            (mkApp2 (mkApp (mkConst ``FnSpec.pre) gen) args h)))
      let postTy ← withLocalDeclD `args (← mkAppM ``List #[mkConst ``Value]) fun args =>
        withLocalDeclD `h (mkConst ``Heap) fun h => withLocalDeclD `v (mkConst ``Value) fun v =>
          withLocalDeclD `h' (mkConst ``Heap) fun h' => do
            mkForallFVars #[args, h, v, h'] (← mkArrow (mkApp2 (mkApp (mkConst ``FnSpec.pre) sF) args h)
              (← mkArrow (mkApp4 (mkApp (mkConst ``FnSpec.post) gen) args h v h')
                (mkApp4 (mkApp (mkConst ``FnSpec.post) sF) args h v h')))
      let lname := match gen.constName? with
        | some c => c.getPrefix.getString!
        | none => s!"lib{k}"
      let gp ← leaf preTy s!"{lname}.bridge.pre"
      let gq ← leaf postTy s!"{lname}.bridge.post"
      for g in [gp, gq] do
        let s ← saveState
        try bridge g catch _ => s.restore; goals := goals.push g
      items := items.push (← mkAppOptM ``LibSpec.weaken #[e, gen, sF, hyps[k]!, mkMVar gp, mkMVar gq])
  for k in (List.range exts.size).reverse do
    let rest ← Cmd.listOf (mkConst ``Library) (exts.extract (k + 1) exts.size)
    let libsRest ← Cmd.listOf (mkConst ``TSpec) (libs.extract (k + 1) libs.size)
    pf := mkAppN (mkConst ``LibsOk.cons) #[libs[k]!, libsRest, exts[k]!, rest, items[k]!, pf]
  return (pf, goals)

def claimProof (ns : Name) (A R : Expr) (hall : Expr) (claim : Expr) (lemmas : Array Expr) :
    MetaM (Expr × Array MVarId) := do
  let body ← unfoldConst claim
  forallTelescope body fun xs concl => do
    let mut extArr : Array Expr := #[]
    let mut hyps : Array Expr := #[]
    let mut gens : Array Expr := #[]
    for x in xs do
      let t ← inferType x
      if t.isConstOf ``Library then extArr := extArr.push x
      else if t.isAppOfArity ``LibSpec 2 then
        hyps := hyps.push x
        gens := gens.push (t.getArg! 1)
    let concl := concl.consumeMData
    unless concl.isAppOfArity ``Correct 3 do throwError "vjl_verify: unexpected claim {concl}"
    let P := concl.getArg! 0
    let f := concl.getArg! 1
    let gen := concl.getArg! 2
    let base := claim.constName!.getPrefix
    unless (← getEnv).contains (base ++ `tspec) do throwError "vjl_verify: {base} has no `vjl_spec`"
    let s := mkConst (base ++ `tspec)
    let sF := mkApp (mkConst ``TSpec.toFnSpec) s
    let extL ← Cmd.listOf (mkConst ``Library) extArr
    let hR := mkAppN (mkConst (ns ++ `tprog ++ `denotes)) extArr
    let (hL, lgoals) ← libsProof A extArr hyps gens
    let hspec ← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``TSpec) s)
    let corr ← mkAppOptM ``TAnnot.correct #[P, extL, R, A, hR, hL, hall, f, s, hspec]
    let name := base.replacePrefix ns .anonymous
    let preTy ← withLocalDeclD `args (← mkAppM ``List #[mkConst ``Value]) fun args =>
      withLocalDeclD `h (mkConst ``Heap) fun h => do
        mkForallFVars #[args, h] (← mkArrow (mkApp2 (mkApp (mkConst ``FnSpec.pre) gen) args h)
          (mkApp2 (mkApp (mkConst ``FnSpec.pre) sF) args h))
    let postTy ← withLocalDeclD `args (← mkAppM ``List #[mkConst ``Value]) fun args =>
      withLocalDeclD `h (mkConst ``Heap) fun h => withLocalDeclD `v (mkConst ``Value) fun v =>
        withLocalDeclD `h' (mkConst ``Heap) fun h' => do
          mkForallFVars #[args, h, v, h'] (← mkArrow (mkApp2 (mkApp (mkConst ``FnSpec.pre) gen) args h)
            (← mkArrow (mkApp4 (mkApp (mkConst ``FnSpec.post) sF) args h v h')
              (mkApp4 (mkApp (mkConst ``FnSpec.post) gen) args h v h')))
    let gp ← leaf preTy s!"{name}.bridge.pre"
    let gq ← leaf postTy s!"{name}.bridge.post"
    let refinements ← lemmas.filterM fun lem => do
      return (← inferType lem).getForallBody.getAppFn.isConstOf (base ++ `ensures)
    let mut goals := lgoals
    for g in [gp, gq] do
      let st ← saveState
      if g == gq && !refinements.isEmpty then
        let closed ← Stage.bounded do
          try bridge g refinements; return true catch _ => return false
        if closed then continue
        st.restore
      try bridge g catch _ => st.restore; goals := goals.push g
    let pf ← mkAppOptM ``Correct.weaken #[P, f, sF, gen, corr, mkMVar gp, mkMVar gq]
    return (← mkLambdaFVars xs pf, goals)

def grindLeaf (E : Stage.Closer) (g : MVarId) : TacticM Bool := do
  let s ← saveState
  try
    let t ← instantiateMVars (← g.getType)
    let g0 ← match Stage.obl? t with
      | some (_, _, p) => g.replaceTargetDefEq p
      | none => pure g
    if ← Stage.closesWith g0 (← `(tactic| grind)) then return true
    let some g1 ← g0.withContext (Stage.nonlinear E g0) | return true
    if ← Stage.closesWith g1 (← `(tactic| grind [Vjl.idx_set, Vjl.mem_irange])) then return true
    s.restore
    return false
  catch _ =>
    s.restore
    return false

def verify (g : MVarId) (ls : Array Syntax) (useGrind : Bool := false) (per : Array (Syntax × Array Syntax) := #[]) :
    TacticM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let .const claims _ := t.consumeMData | throwError "vjl_verify: the goal is not `Claims`"
  let ns := claims.getPrefix
  let R := mkConst (ns ++ `tprog)
  let A := mkConst (ns ++ `tannot)
  unless (← getEnv).contains (ns ++ `tannot) do throwError "vjl_verify: no `vjl_program` in {ns}"
  let lemmas ← ls.mapM fun l => Stage.elabLemma l
  let extra ← per.mapM fun (f, fls) => do
    let base ← Cmd.resolveBase f
    unless (← getEnv).contains (base ++ `tspec) do throwErrorAt f "vjl_verify: {f.getId} has no `vjl_spec`"
    return ((← Cmd.hintInfo base).id, ← fls.mapM fun l => Stage.elabLemma l)
  let (hall, svcOpen) ← svcGoals ns R A lemmas extra useGrind (← Stage.ownerName)
  let svcOpen ← if useGrind then do
      let E ← Stage.mkCloser lemmas
      svcOpen.filterM fun g => do return !(← Stage.bounded (grindLeaf E g))
    else pure svcOpen
  let parts ← conjuncts (← unfoldConst t)
  let mut proofs : Array (Expr × Expr) := #[]
  let mut bridgeOpen : Array MVarId := #[]
  let mut sideOpen : Array MVarId := #[]
  for c in parts do
    let c := c.consumeMData
    let some n := c.constName? | throwError "vjl_verify: unexpected claim {c}"
    if n.getString! == "Claim" then
      let localLemmas : Array Expr ← if extra.isEmpty then pure #[] else do
        let id := (← Cmd.hintInfo n.getPrefix).id
        pure (((extra.find? (·.1 == id)).map Prod.snd).getD #[])
      let (pf, gs) ← claimProof ns A R hall c (lemmas ++ localLemmas)
      proofs := proofs.push (c, pf)
      bridgeOpen := bridgeOpen ++ gs
    else
      let m ← mkFreshExprSyntheticOpaqueMVar c (Name.mkSimple (toString (n.replacePrefix ns .anonymous)))
      unless ← Stage.bounded (sideClaim m.mvarId! ls lemmas) do sideOpen := sideOpen.push m.mvarId!
      proofs := proofs.push (c, m)
  g.assign (andProof proofs.toList)
  return (svcOpen ++ bridgeOpen ++ sideOpen).toList

def boundedVerify (g : MVarId) (run : TacticM (List MVarId)) : TacticM (List MVarId) := do
  let c ← readThe Core.Context
  if c.maxHeartbeats == 0 then return ← run
  let used := (← IO.getNumHeartbeats) - c.initHeartbeats
  let left := c.maxHeartbeats - used
  let reserve := min 1000000 (left / 8)
  let state ← saveState
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := max 1 (left - reserve) })
      (Core.withCurrHeartbeats run))
    fun e => do
      unless e.isMaxHeartbeat do throw e
      state.restore
      let t ← g.getType
      let cs ← conjuncts (← unfoldConst t)
      let ns := t.constName!.getPrefix
      let gs ← cs.mapM fun c => leaf c (toString (c.constName!.replacePrefix ns .anonymous))
      g.assign (andProof (cs.zip (gs.map mkMVar)))
      let tags := (← gs.mapM (·.getTag)).map MessageData.ofName
      logWarning m!"vjl_verify ran out of heartbeats (maxHeartbeats {c.maxHeartbeats / 1000}), so it proved \
        nothing and left the top-level claims as goals: {MessageData.joinSep tags ", "}. The goals of a finished \
        run, and their `case` tags, do not exist. To finish the run, raise the limit with \
        `set_option maxHeartbeats N in` before the theorem."
      return gs

syntax verifyFor := " for " ident " [" term,* "]"

syntax (name := verifyTac) "vjl_verify" (&" grind")? (" [" term,* "]")? (ppSpace verifyFor)* : tactic

@[tactic verifyTac] def evalVerify : Tactic := fun stx => do
  let ls := if stx[2].isNone then #[] else stx[2][1].getSepArgs
  let per := stx[3].getArgs.map fun p => (p[1], p[3].getSepArgs)
  let g ← getMainGoal
  let (g, models) ← match (← instantiateMVars (← g.getType)).consumeMData.constName? with
    | some c => Model.assume g c.getPrefix
    | none => pure (g, #[])
  let gs ← boundedVerify g (verify g ls (!stx[1].isNone) per)
  replaceMainGoal (models.toList ++ gs)

end Vjl.Logic.Verify
