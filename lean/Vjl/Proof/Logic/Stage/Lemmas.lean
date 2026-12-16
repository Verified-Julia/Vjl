/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage.Facts

open Lean Meta Elab Tactic

namespace Vjl.Logic.Stage

def skipHead : List Name :=
  [``Eq, ``Ne, ``LE.le, ``LT.lt, ``GE.ge, ``GT.gt, ``Not, ``And, ``Or, ``Iff, ``HAdd.hAdd, ``HSub.hSub,
    ``HMul.hMul, ``HDiv.hDiv, ``HMod.hMod, ``Neg.neg, ``Nat.cast, ``NatCast.natCast, ``Int.cast,
    ``IntCast.intCast, ``OfNat.ofNat, ``List.length, ``Membership.mem, ``Int.toNat]

def structural (ty : Expr) : Bool :=
  match ty.getAppFn with
  | .const c _ => !skipHead.contains c
  | _ => false

abbrev ArithCache := IO.Ref (Std.HashMap Expr (Option Expr))

def proveArithC (cache : ArithCache) (p : Expr) : MetaM (Option Expr) := do
  if p.hasExprMVar then return none
  if let some r := (← cache.get)[p]? then return r
  let r ← proveArith p
  cache.modify (·.insert p r)
  return r

def fillPremises (cache : ArithCache) (ys : Array Expr) : MetaM Unit := do
  for y in ys do
    let yty ← instantiateMVars (← inferType y)
    unless (← instantiateMVars y).hasExprMVar && yty.hasExprMVar && structural yty do continue
    unless ← isProp yty do continue
    for d in ← getLCtx do
      if (← instantiateMVars y).hasExprMVar && !d.isImplementationDetail then
        let s ← saveState
        if ← withReducible (isDefEq d.type yty) then y.mvarId!.assign d.toExpr else s.restore
  for y in ys do
    if (← instantiateMVars y).hasExprMVar && !(← isProp (← inferType y)) then
      let mut used := false
      for z in ys do
        unless (← instantiateMVars z).hasExprMVar do continue
        if ((← instantiateMVars (← inferType z)).findMVar? (· == y.mvarId!)).isSome then used := true
      if !used then failure
  for y in ys do
    let y' ← instantiateMVars y
    unless y'.hasExprMVar do continue
    let yty ← instantiateMVars (← inferType y)
    unless ← isProp yty do continue
    let mut h? : Option Expr := none
    for d in ← getLCtx do
      if h?.isNone && !d.isImplementationDetail then
        if ← withReducible (isDefEq d.type yty) then h? := some d.toExpr
    match h? with
    | some h => y.mvarId!.assign h
    | none => match ← proveArithC cache yty with
      | some q => y.mvarId!.assign q
      | none => failure

partial def appTerms (e : Expr) (p : Expr → Bool) (acc : Array Expr := #[]) : Array Expr :=
  match e with
  | .app .. =>
    let acc := if p e && !acc.contains e then acc.push e else acc
    e.getAppArgs.foldl (fun acc a => appTerms a p acc) (appTerms e.getAppFn p acc)
  | .forallE _ t b _ | .lam _ t b _ => if b.hasLooseBVars then appTerms t p acc else appTerms b p (appTerms t p acc)
  | .mdata _ b => appTerms b p acc
  | _ => acc

def poolOf (g : MVarId) : MetaM (Array Expr) := g.withContext do
  let mut pool : Array Expr := appTerms (← instantiateMVars (← g.getType)) (fun x => !x.hasLooseBVars)
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      pool := appTerms (← instantiateMVars d.type) (fun x => !x.hasLooseBVars) pool
  return pool

def useLemmaIn (cache : ArithCache) (g : MVarId) (pool : Array Expr) (lem : Expr) : MetaM (MVarId × Array Expr) :=
    g.withContext do
  let lty ← inferType lem
  if !lty.isForall && !lem.hasMVar && (← isProp lty) then
    let (_, g) ← g.assertHypotheses #[{ userName := `this, type := lty, value := lem }]
    return (g, #[lty])
  let pats (concl : Expr) : Array Expr := appTerms concl fun x => x.hasMVar && structural x
  let (ys0, _, concl) ← forallMetaTelescope lty
  let heads := (pats concl).map (·.getAppFn)
  let mut seeds : Array (Nat × Expr) := #[]
  if heads.isEmpty then
    let mut k? : Option Nat := none
    for (y, i) in ys0.zipIdx do
      let yty ← inferType y
      if k?.isNone && (← isProp yty) && structural yty then k? := some i
    if let some k := k? then
      let head := (← inferType ys0[k]!).getAppFn
      for d in ← getLCtx do
        if !d.isImplementationDetail && (← instantiateMVars d.type).getAppFn == head then
          seeds := seeds.push (k, d.toExpr)
  else
    let ps := pats concl
    let mut byPrem : Array Expr := #[]
    for z in ys0 do
      let zt ← inferType z
      if (← isProp zt) && structural zt then
        for y in ys0 do
          if (zt.findMVar? (· == y.mvarId!)).isSome && !byPrem.contains y then byPrem := byPrem.push y
    let need := ys0.filter fun y => (concl.findMVar? (· == y.mvarId!)).isSome && !byPrem.contains y
    let cover (e : Expr) : Nat := (need.filter fun y => (e.findMVar? (· == y.mvarId!)).isSome).size
    let best := ps.foldl (fun m e => max m (cover e)) 0
    for j in [0:heads.size] do
      let pat := ps[j]!
      if cover pat < best then continue
      let pargs := pat.getAppArgs
      let mut fixed : Array (Nat × Expr) := #[]
      for (a, i) in pargs.zipIdx do
        if !a.hasMVar && (← inferType a).isSort then fixed := fixed.push (i, a)
      for t in pool do
        if t.getAppFn == heads[j]! && t.getAppNumArgs == pargs.size &&
            fixed.all (fun (i, a) => t.getArg! i == a) then
          seeds := seeds.push (j, t)
  let mut found : Array Hypothesis := #[]
  let mut seen : Array Expr := #[]
  for (j, t) in seeds do
    let s ← saveState
    let inst? ← observing? do
      let (ys, _, concl') ← forallMetaTelescope lty
      if heads.isEmpty then
        let some y := ys[j]? | failure
        unless ← withReducible (isDefEq (← inferType y) (← inferType t)) do failure
        y.mvarId!.assign t
      else
        let some pat := (pats concl')[j]? | failure
        unless ← withReducible (isDefEq pat t) do failure
      fillPremises cache ys
      let pf := (← instantiateMVars (mkAppN lem ys)).headBeta
      if pf.hasExprMVar then failure
      return (← instantiateMVars concl', pf)
    s.restore
    if let some (ty, pf) := inst? then
      unless seen.contains ty do
        seen := seen.push ty
        found := found.push { userName := `this, type := ty, value := pf }
  if found.isEmpty then return (g, #[])
  let (_, g) ← g.assertHypotheses found
  return (g, found.map (·.type))

def useLemma (g : MVarId) (lem : Expr) : MetaM MVarId := do
  return (← useLemmaIn (← IO.mkRef {}) g (← poolOf g) lem).1

def useLemmas (g : MVarId) (lems : Array Expr) : MetaM MVarId := do
  if lems.isEmpty then return g
  let mut pool ← poolOf g
  let mut g := g
  let cache : ArithCache ← IO.mkRef {}
  for l in lems do
    let (g', tys) ← useLemmaIn cache g pool l
    unless tys.isEmpty do cache.modify fun c => c.filter fun _ v => v.isSome
    g := g'
    for t in tys do pool := appTerms t (fun x => !x.hasLooseBVars) pool
  return g

end Vjl.Logic.Stage
