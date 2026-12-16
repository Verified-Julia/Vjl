/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Tactic

open Lean Meta Elab

namespace Vjl

universe u v w

def FrameProbe {α : Sort u} {β : Sort v} {γ : Sort w} (_n : String) (_xs : α) (_cur : β) (_ys : γ) : Prop := True

end Vjl

register_option vjl.loopFrames : Bool := {
  defValue := true
  descr := "keep at each loop head the facts established before the loop about what the loop does not change"
}

namespace Vjl.Logic.Frame

structure Cut where
  name : String
  slots : Array Nat
  names : Array String
  fields : Array Expr
  frame : Expr
  deriving Inhabited

structure Start where
  xs : Expr
  cur : Expr
  ys : Expr
  ysC : Array Expr
  curC : Array Expr
  deriving Inhabited

structure Arrival where
  seg : Nat
  tgt : Nat
  goal : MVarId
  xs : Array Expr
  cur : Array Expr
  ys : Array Expr
  start : Option Start
  deriving Inhabited

partial def tuple (e : Expr) (acc : Array Expr := #[]) : Option (Array Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Prod.mk 4 then tuple (e.getArg! 3) (acc.push (e.getArg! 2))
  else if e.isConstOf ``Unit.unit || e.isConstOf ``PUnit.unit then some acc
  else none

def probe? (e : Expr) : Option (String × Expr × Expr × Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Vjl.FrameProbe 7 then
    match (e.getArg! 3).consumeMData with
    | .lit (.strVal s) => some (s, e.getArg! 4, e.getArg! 5, e.getArg! 6)
    | _ => none
  else none

def withFrame (c : Cut) (frame : Expr) : Expr :=
  mkAppN (mkConst ``TCut.mk) (c.fields.push frame)

def probeFrame (c : Cut) : MetaM Expr :=
  lambdaTelescope c.frame fun vs _ => do
    unless vs.size == 3 do throwError "vjl: unexpected frame of {c.name}"
    let ts ← vs.mapM fun v => inferType v
    let us ← ts.mapM fun t => getLevel t
    mkLambdaFVars vs (mkAppN (mkConst ``Vjl.FrameProbe us.toList) (ts ++ #[mkStrLit c.name] ++ vs))

def arrivals (cuts : Array Cut) (seg : Nat) (gs : List MVarId) : MetaM (Option (Array Arrival)) := do
  let mut out := #[]
  for g in gs do
    let t := (← instantiateMVars (← g.getType)).consumeMData
    unless t.isAppOfArity ``Obl 3 do continue
    let some (n, xs, cur, ys) := probe? (t.getArg! 2) | continue
    let some tgt := cuts.findIdx? (·.name == n) | return none
    let some xs := tuple xs | return none
    let some cur := tuple cur | return none
    let some ys := tuple ys | return none
    let mut start := none
    if seg > 0 then
      for d in (← g.getDecl).lctx do
        if d.isImplementationDetail then continue
        let some (m, a, b, c) := probe? (← instantiateMVars d.type) | continue
        unless m == cuts[seg - 1]!.name do continue
        let some b' := tuple b | return none
        let some c' := tuple c | return none
        start := some { xs := a, cur := b, ys := c, ysC := c', curC := b' }
      if start.isNone then return none
    out := out.push { seg, tgt, goal := g, xs, cur, ys, start }
  return some out

def closure (n : Nat) (edges : Array (Nat × Nat)) : Array (Array Bool) := Id.run do
  let mut r := (Array.range n).map fun i => (Array.range n).map fun j => i == j
  for (a, b) in edges do
    r := r.set! a (r[a]!.set! b true)
  for k in [0:n] do
    for i in [0:n] do
      if r[i]![k]! then
        for j in [0:n] do
          if r[k]![j]! then r := r.set! i (r[i]!.set! j true)
  return r

def dominators (n : Nat) (edges : Array (Nat × Nat)) : Array (Array Bool) := Id.run do
  let mut dom := (Array.range n).map fun i =>
    if i == 0 then (Array.range n).map (· == 0) else Array.replicate n true
  let mut changed := true
  let mut rounds := 0
  while changed && rounds < n + 2 do
    changed := false
    rounds := rounds + 1
    for v in [1:n] do
      let preds := edges.filterMap fun (a, b) => if b == v && a != v then some a else none
      let mut next := Array.replicate n (!preds.isEmpty)
      for p in preds do
        next := (Array.range n).map fun i => next[i]! && dom[p]![i]!
      next := next.set! v true
      if next != dom[v]! then
        dom := dom.set! v next
        changed := true
  return dom

def root (s : String) : String :=
  let cs := (s.toList.reverse.dropWhile fun c => c.isDigit || ('₀' ≤ c && c ≤ '₉')).reverse
  String.ofList (if cs.getLast? == some '_' then cs.dropLast else cs)

def skipName (n : Name) : Bool :=
  let s := root (VC.nameStr n)
  s == "pre" || s == "frame" || s.endsWith "_range" || s.endsWith "_len" || s.endsWith "_elems"

def factName (n : Name) : String :=
  if !VC.accessible n then "before" else
    let s := VC.nameStr n
    if root s == "inv" then "outer" ++ (s.drop 3).toString else s

partial def hypParts (p : Expr) (acc : Array (String × Expr) := #[]) : MetaM (Array (String × Expr)) := do
  let p := p.consumeMData
  if p.isAppOfArity ``And 2 then return ← hypParts (p.getArg! 1) (← hypParts (p.getArg! 0) acc)
  if p.isConstOf ``True then return acc
  if p.isAppOfArity ``Hyp 2 then
    let n := (← VC.evalStr (p.getArg! 0)).getD "before"
    return acc.push (n, (p.getArg! 1).consumeMData)
  return acc.push ("before", p)

def trivialFact (p : Expr) : Bool :=
  let p := p.consumeMData
  p.isConstOf ``True || (p.isAppOfArity ``Eq 3 && p.getArg! 1 == p.getArg! 2)

partial def component (e : Expr) : Bool :=
  match e.consumeMData with
  | .fvar _ => true
  | .proj _ _ b => component b
  | e => match e.getAppFn, e.getAppArgs with
    | .const n _, #[_, _, b] => (n == ``Prod.fst || n == ``Prod.snd) && component b
    | _, _ => false

def replaceAll (e : Expr) (rs : Array (Expr × Expr)) : Expr :=
  rs.foldl (fun acc (t, r) => acc.replace fun x => if x == t then some r else none) e

def frameOf (vs : Array Expr) (facts : Array (String × Expr)) : MetaM Expr := do
  let parts := facts.map fun (n, p) => mkApp2 (mkConst ``Hyp) (mkStrLit n) p
  let body := match parts.back? with
    | none => mkConst ``True
    | some last => parts.pop.foldr (fun a acc => mkApp2 (mkConst ``And) a acc) last
  mkLambdaFVars vs body

def projections (x : Expr) (n : Nat) : MetaM (Array Expr) := do
  let mut out := #[]
  let mut e := x
  for _ in [0:n] do
    out := out.push (← mkAppM ``Prod.fst #[e])
    e ← mkAppM ``Prod.snd #[e]
  return out

structure Keep where
  ys : Array Bool
  cur : Array Bool
  deriving Inhabited

def rawFacts (r : Arrival) (frames : Array Expr) : MetaM (Option (Array (String × Expr))) := r.goal.withContext do
  let mut ctx : Array (String × Expr) := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    unless ← isProp d.type do continue
    let ty ← instantiateMVars d.type
    if (probe? ty).isSome then continue
    if VC.accessible d.userName && skipName d.userName then continue
    ctx := ctx.push (factName d.userName, ty)
  if r.seg > 0 then
    let some st := r.start | return none
    let app := (frames[r.seg - 1]!).beta #[st.xs, st.cur, st.ys]
    let (e, _) ← (VC.red app).run {}
    ctx := ctx ++ (← hypParts e)
  return some ctx

def factsOf (r : Arrival) (raw : Array (String × Expr)) (vs xsP curP ysP : Array Expr) (keep : Keep)
    (names curNames : Array String) : MetaM (Array (String × Expr)) := do
  let allowed := vs.map (·.fvarId!)
  let mut maps : Array (Expr × Expr × String) := #[]
  for p in [0:ysP.size] do
    if keep.ys[p]! then
      if let some t := r.ys[p]? then maps := maps.push (VC.boolNorm t, ysP[p]!, names[p]?.getD "x")
  for j in [0:curP.size] do
    if keep.cur[j]! then
      if let some t := r.cur[j]? then maps := maps.push (t, curP[j]!, curNames[j]?.getD "x")
  let mut rs : Array (Expr × Expr) := #[]
  for (t, p, _) in maps do
    if component t && !rs.any (fun (u, _) => u == t) then rs := rs.push (t, p)
  for i in [0:xsP.size] do
    if let some t := r.xs[i]? then
      if t.isFVar && !rs.any (fun (u, _) => u == t) then rs := rs.push (t, xsP[i]!)
  let closed (e : Expr) : Bool := !e.hasAnyFVar fun f => !allowed.contains f
  let xsMap := (r.xs.zip xsP).filter fun (t, _) => t.isFVar
  let mut facts : Array (String × Expr) := #[]
  for (t, p, name) in maps do
    let own := rs.filter fun (u, q) => !(u == t && q == p)
    let d := replaceAll (replaceAll t own) xsMap
    if closed d && d != p then
      facts := facts.push (name ++ "_def", ← mkEq p d)
  for (m, p) in raw do
    let q := replaceAll p rs
    if closed q && !trivialFact q then facts := facts.push (m, q)
  return facts

def compute (cuts : Array Cut) (recs : Array Arrival) (curNames : Array String) :
    MetaM (Option (Array Expr)) := do
  let n := cuts.size + 1
  let edges := recs.filterMap fun r => if r.seg != r.tgt + 1 then some (r.seg, r.tgt + 1) else none
  let reach := closure n edges
  let dom := dominators n edges
  let nested (c d : Nat) : Bool := d == c || (dom[d]![c]! && reach[d]![c]! && reach[0]![d]!)
  let pos (k slot : Nat) : Option Nat := cuts[k]!.slots.idxOf? slot
  let mut keeps : Array Keep := #[]
  for ci in [0:cuts.size] do
    let c := ci + 1
    let cut := cuts[ci]!
    let mut ys := Array.replicate cut.slots.size true
    let mut cur := Array.replicate curNames.size true
    for r in recs do
      unless nested c r.seg && nested c (r.tgt + 1) do continue
      let some st := r.start | return none
      for j in [0:cur.size] do
        if r.cur[j]? != st.curC[j]? then cur := cur.set! j false
      for p in [0:cut.slots.size] do
        let slot := cut.slots[p]!
        let some q := pos r.tgt slot | continue
        let term := r.ys[q]?
        let before := (pos (r.seg - 1) slot).bind fun q' => st.ysC[q']?
        if term.isNone || before.isNone || term.map VC.boolNorm != before.map VC.boolNorm then ys := ys.set! p false
    keeps := keeps.push { ys, cur }
  let first (ci : Nat) : Array Arrival := recs.filter fun r => r.tgt == ci && !nested (ci + 1) r.seg
  let mut order : Array Nat := #[]
  let mut done := Array.replicate cuts.size false
  for _ in [0:cuts.size] do
    for ci in [0:cuts.size] do
      if done[ci]! then continue
      if (first ci).all fun r => r.seg == 0 || done[r.seg - 1]! then
        order := order.push ci
        done := done.set! ci true
  unless order.size == cuts.size do return none
  let mut frames : Array Expr := cuts.map (·.frame)
  for ci in order do
    let cut := cuts[ci]!
    let rs := first ci
    if rs.isEmpty then continue
    let mut raws : Array (Array (String × Expr)) := #[]
    for r in rs do
      let some raw ← rawFacts r frames | return none
      raws := raws.push raw
    let keep := keeps[ci]!
    let fr ← lambdaTelescope cut.frame fun vs _ => do
      let xsP ← projections vs[0]! (rs[0]!.xs.size)
      let curP ← projections vs[1]! curNames.size
      let ysP ← projections vs[2]! cut.slots.size
      let mut sets : Array (Array (String × Expr)) := #[]
      for (r, raw) in rs.zip raws do
        sets := sets.push (← factsOf r raw vs xsP curP ysP keep cut.names curNames)
      let base := sets[0]!
      let common := base.filter fun (_, p) => sets.all fun s => s.any fun (_, q) => q == p
      let mut seen : Array Expr := #[]
      let mut out : Array (String × Expr) := #[]
      for (m, p) in common do
        if seen.contains p then continue
        seen := seen.push p
        out := out.push (m, p)
      frameOf vs out
    frames := frames.set! ci fr
  return some frames

def probe (cuts : Array Cut) (curNames : Array String) (segment : Array Expr → Nat → MetaM Expr) :
    MetaM (Array Expr) := withoutModifyingState do
  let probes ← cuts.mapM fun c => do return withFrame c (← probeFrame c)
  let mut recs : Array Arrival := #[]
  for k in [0:cuts.size + 1] do
    let m ← mkFreshExprSyntheticOpaqueMVar (← segment probes k)
    let gs ← try VC.vc m.mvarId! catch _ => return cuts.map (·.frame)
    let some rs ← arrivals cuts k gs | return cuts.map (·.frame)
    recs := recs ++ rs
  let some fs ← compute cuts recs curNames | return cuts.map (·.frame)
  return fs

def frames (fn : String) (cuts : Array Cut) (curNames : Array String) (segment : Array Expr → Nat → MetaM Expr) :
    MetaM (Array Expr) := do
  if cuts.isEmpty || !vjl.loopFrames.get (← getOptions) then return cuts.map (·.frame)
  let c ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - c.initHeartbeats
  let budget := if c.maxHeartbeats == 0 then 0 else max 1 ((c.maxHeartbeats - min used c.maxHeartbeats) / 2)
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := budget })
      (Core.withCurrHeartbeats (probe cuts curNames segment)))
    fun e => do
      unless e.isMaxHeartbeat do throw e
      logWarning m!"vjl: {fn}: the facts its loop heads keep from before the loops were not computed \
        within half of the remaining heartbeats; its loops keep only their invariants"
      return cuts.map (·.frame)

end Vjl.Logic.Frame
