/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.ContractEval
import Lean.Elab.Tactic.Basic

namespace Vjl.Contract.Eval

open Lean Meta Elab Tactic

initialize registerTraceClass `vjl.contract

register_option vjl.contractBudget : Nat := {
  defValue := 100000
  descr := "heartbeats (in thousands) the simplification fallback of vjl_contract_semantics may spend on a goal the syntax-directed prover leaves open"
}

structure Val where
  v : Lean.Expr
  ds : Array Lean.Expr
  pf : Lean.Expr

structure Pred where
  t : Lean.Expr
  f : Lean.Expr
  d : Lean.Expr
  pf : Lean.Expr

structure Ctx where
  facts : Array (Lean.Expr × Lean.Expr) := #[]
  eqns : Array (Name × Name) := #[]
  failures : Option (IO.Ref (Std.HashSet UInt64)) := none

abbrev M := ReaderT Ctx MetaM

def propList (xs : Array Lean.Expr) : MetaM Lean.Expr := mkListLit (mkSort Level.zero) xs.toList

def conjOf (xs : Array Lean.Expr) : MetaM Lean.Expr := return mkApp (mkConst ``Conj) (← propList xs)

partial def listItems? (e : Lean.Expr) : Option (Array Lean.Expr) :=
  go e.consumeMData #[]
where
  go (e : Lean.Expr) (acc : Array Lean.Expr) : Option (Array Lean.Expr) :=
    if e.isAppOfArity ``List.nil 1 then some acc
    else if e.isAppOfArity ``List.cons 3 then go (e.getArg! 2).consumeMData (acc.push (e.getArg! 1))
    else none

def conjItems? (e : Lean.Expr) : Option (Array Lean.Expr) :=
  let e := e.consumeMData
  if e.isAppOfArity ``Conj 1 then listItems? e.appArg! else none

partial def renderConj (e : Lean.Expr) : Lean.Expr :=
  match conjItems? e with
  | some items =>
    if items.isEmpty then mkConst ``True
    else items.pop.foldr (fun p acc => mkAnd (renderConj p) acc) (renderConj items.back!)
  | none =>
    match e with
    | .app f a => .app (renderConj f) (renderConj a)
    | .forallE n d b bi => .forallE n (renderConj d) (renderConj b) bi
    | .lam n d b bi => .lam n (renderConj d) (renderConj b) bi
    | .mdata _ b => renderConj b
    | e => e

partial def evalLists (e : Lean.Expr) : Lean.Expr :=
  match e with
  | .app .. =>
    let f := e.getAppFn
    let args := e.getAppArgs.map evalLists
    let rebuilt := mkAppN f args
    if f.isConstOf ``HAppend.hAppend && args.size == 6 && (args[0]!).isAppOfArity ``List 1 &&
        (args[0]!).appArg!.isProp then
      match listItems? args[4]!, listItems? args[5]! with
      | some xs, some _ =>
        xs.foldr (fun x acc => mkApp3 (mkConst ``List.cons [Level.zero]) (mkSort Level.zero) x acc) args[5]!
      | _, _ => rebuilt
    else rebuilt
  | .forallE n d b bi => .forallE n (evalLists d) (evalLists b) bi
  | .lam n d b bi => .lam n (evalLists d) (evalLists b) bi
  | .mdata _ b => evalLists b
  | e => e

def isTrueProp (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  e.isConstOf ``True || (conjItems? e).any (·.isEmpty)

def bounded? (n : Nat) (k : MetaM α) : MetaM (Option α) := do
  let s ← saveState
  tryCatchRuntimeEx
    (some <$> withTheReader Core.Context (fun c => { c with maxHeartbeats := n * 1000 }) (Core.withCurrHeartbeats k))
    fun _ => do s.restore; return none

def finishVal (pf : Lean.Expr) : MetaM Val := do
  let ty ← instantiateMVars (← inferType pf)
  let ty := evalLists (← Core.betaReduce ty)
  unless ty.isAppOfArity ``Sum 4 do throwError "vjl_contract: unexpected summary {ty}"
  let some items := conjItems? (ty.getArg! 3) | throwError "vjl_contract: unexpected definedness {ty}"
  let items := items.map renderConj
  let ty := mkApp4 ty.getAppFn (ty.getArg! 0) (ty.getArg! 1) (ty.getArg! 2) (mkApp (mkConst ``Conj) (← propList items))
  return ⟨ty.getArg! 2, items, ← mkExpectedTypeHint pf ty⟩

def finishPred (pf : Lean.Expr) : MetaM Pred := do
  let ty ← instantiateMVars (← inferType pf)
  let ty := evalLists (← Core.betaReduce ty)
  unless ty.isAppOfArity ``PSum 4 do throwError "vjl_contract: unexpected predicate summary {ty}"
  let d := ty.getArg! 3
  let d ← match conjItems? d with
    | some items => conjOf (items.map renderConj)
    | none => if d.consumeMData.isConstOf ``True then conjOf #[] else pure (renderConj d)
  let t := renderConj (ty.getArg! 1)
  let f := renderConj (ty.getArg! 2)
  let ty := mkApp4 ty.getAppFn (ty.getArg! 0) t f d
  return ⟨t, f, d, ← mkExpectedTypeHint pf ty⟩

partial def factsOf (pf ty : Lean.Expr) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let t := (← instantiateMVars ty).consumeMData
  let mut out := #[(pf, t)]
  if t.isAppOfArity ``And 2 then
    let a := t.getArg! 0
    let b := t.getArg! 1
    out := out ++ (← factsOf (mkApp3 (mkConst ``And.left) a b pf) a)
    out := out ++ (← factsOf (mkApp3 (mkConst ``And.right) a b pf) b)
  else if t.isAppOfArity ``Not 1 && (t.getArg! 0).consumeMData.isAppOfArity ``Or 2 then
    let o := (t.getArg! 0).consumeMData
    let a := o.getArg! 0
    let b := o.getArg! 1
    let q := mkAnd (mkNot a) (mkNot b)
    let p := mkApp3 (mkConst ``Iff.mp) t q (mkApp2 (mkConst ``not_or) a b)
    out := out ++ (← factsOf (mkApp p pf) q)
  else if t.isAppOfArity ``Not 1 && (t.getArg! 0).consumeMData.isAppOfArity ``Eq 3 &&
      ((t.getArg! 0).consumeMData.getArg! 2).consumeMData.isAppOfArity ``List.nil 1 then
    let e := (t.getArg! 0).consumeMData
    let h ← mkAppOptM ``one_le_length_of_ne_nil #[none, e.getArg! 1, pf]
    out := out.push (h, ← inferType h)
  else if t.isAppOfArity ``Membership.mem 5 then
    let s := (t.getArg! 3).consumeMData
    if s.isAppOfArity ``Vjl.irange 2 then
      let x := t.getArg! 4
      let lo := s.getArg! 0
      let hi := s.getArg! 1
      let q := mkAnd (← mkAppM ``LE.le #[lo, x]) (← mkAppM ``LE.le #[x, hi])
      let p := mkApp3 (mkConst ``Iff.mp) t q (mkApp3 (mkConst ``Vjl.mem_irange) x lo hi)
      out := out ++ (← factsOf (mkApp p pf) q)
  return out

def withHyp (n : Name) (ty : Lean.Expr) (k : Lean.Expr → M α) : M α :=
  withLocalDeclD n ty fun h => do
    let fs ← factsOf h ty
    withReader (fun c => { c with facts := c.facts ++ fs }) (k h)

def isLit (e : Lean.Expr) : Bool :=
  let e := e.consumeMData
  e.int?.isSome || e.nat?.isSome || e.rawNatLit?.isSome

def decidableShape (p : Lean.Expr) : Bool :=
  let p := p.consumeMData
  if p.isAppOfArity ``Ne 3 then (p.getArg! 0).isConstOf ``Int && isLit (p.getArg! 1)
  else if p.isAppOfArity ``LE.le 4 then (p.getArg! 0).isConstOf ``Int && isLit (p.getArg! 2) && isLit (p.getArg! 3)
  else if p.isAppOfArity ``And 2 then
    let a := (p.getArg! 0).consumeMData
    let b := (p.getArg! 1).consumeMData
    a.isAppOfArity ``LE.le 4 && isLit (a.getArg! 3) && b.isAppOfArity ``Vjl.IntTy.InRange 2 && isLit (b.getArg! 1)
  else false

def closedDecide? (p : Lean.Expr) : MetaM (Option Lean.Expr) := do
  if p.hasFVar || p.hasMVar || p.hasLooseBVars then return none
  unless decidableShape p do return none
  unless p.approxDepth.toNat < 64 do return none
  let some inst ← (try synthInstance? (mkApp (mkConst ``Decidable) p) catch _ => pure none) | return none
  let d := mkApp2 (mkConst ``Decidable.decide) p inst
  let some r ← bounded? 200 (withTransparency .default (whnf d)) | return none
  unless r.isConstOf ``Bool.true do return none
  return some (mkApp3 (mkConst ``of_decide_eq_true) p inst
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)))

def isRefl? (p : Lean.Expr) : Option Lean.Expr :=
  if p.isAppOfArity ``LE.le 4 && p.getArg! 2 == p.getArg! 3 && (p.getArg! 0).isConstOf ``Int then
    some (mkApp (mkConst ``Int.le_refl) (p.getArg! 2))
  else none

def boundsAtom (p : Lean.Expr) : Bool :=
  let p := p.consumeMData
  p.isAppOfArity ``And 2 &&
    (let a := (p.getArg! 0).consumeMData
     let b := (p.getArg! 1).consumeMData
     a.isAppOfArity ``LE.le 4 && (a.getArg! 2).int? == some 1 && b.isAppOfArity ``LE.le 4 &&
       a.getArg! 3 == b.getArg! 2 &&
       (let l := (b.getArg! 3).consumeMData
        l.isAppOfArity ``Nat.cast 3 && l.appArg!.consumeMData.isAppOfArity ``List.length 2))

def fromFacts? (p : Lean.Expr) : M (Option Lean.Expr) := do
  for (pf, ty) in (← read).facts.reverse do
    if ty == p then return some pf
  for (pf, ty) in (← read).facts.reverse do
    if (← bounded? 20 (withReducible (isDefEq ty p))) == some true then return some pf
  return none

def isIntExpr (e : Lean.Expr) : Bool := e.consumeMData.isConstOf ``Int

def rangeShape (p : Lean.Expr) : Bool :=
  let p := p.consumeMData
  p.isAppOfArity ``Vjl.IntTy.InRange 2 ||
    ((p.isAppOfArity ``LE.le 4 || p.isAppOfArity ``LT.lt 4) && isIntExpr (p.getArg! 0)) ||
    (p.isAppOfArity ``Ne 3 && isIntExpr (p.getArg! 0)) ||
    (p.isAppOfArity ``Not 1 && (let q := p.appArg!.consumeMData; q.isAppOfArity ``Eq 3 && isIntExpr (q.getArg! 0)))

partial def arithmetic (p : Lean.Expr) : Bool :=
  let p := p.consumeMData
  if p.isAppOfArity ``And 2 || p.isAppOfArity ``Or 2 || p.isAppOfArity ``Iff 2 then
    arithmetic (p.getArg! 0) && arithmetic (p.getArg! 1)
  else if p.isAppOfArity ``Not 1 then arithmetic p.appArg!
  else if p.isArrow then arithmetic p.bindingDomain! && arithmetic p.bindingBody!
  else rangeShape p || (p.isAppOfArity ``Eq 3 && (isIntExpr (p.getArg! 0) || (p.getArg! 0).consumeMData.isConstOf ``Nat))

def elementBound? (ty xs : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let ty := ty.consumeMData
  let .forallE _ d b _ := ty | return none
  unless isIntExpr d do return none
  let .forallE _ m body _ := b | return none
  let m := m.consumeMData
  unless m.isAppOfArity ``Membership.mem 5 && (m.getArg! 4).isBVar do return none
  let body := body.consumeMData
  unless body.isAppOfArity ``Vjl.IntTy.InRange 2 && !(body.getArg! 0).hasLooseBVars do return none
  let coll := m.getArg! 3
  if coll.hasLooseBVars then return none
  unless coll == xs || (← bounded? 20 (withReducible (isDefEq coll xs))) == some true do return none
  return some (body.getArg! 0)

def powAtom (e : Lean.Expr) : Bool :=
  e.isAppOfArity ``HPow.hPow 6 && isIntExpr (e.getArg! 0) &&
    ((e.getArg! 4).consumeMData.int?.any fun b => 1 ≤ b)

partial def rangeAtoms (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  let e := e.consumeMData
  let acc := if !e.hasLooseBVars && !acc.contains e &&
      ((e.isAppOfArity ``Vjl.idx 4 && isIntExpr (e.getArg! 0)) || e.isAppOfArity ``Vjl.IntTy.wrap 2 ||
       e.isAppOfArity ``Int.fdiv 2 || e.isAppOfArity ``Int.fmod 2 || e.isAppOfArity ``Int.tdiv 2 ||
       e.isAppOfArity ``Int.tmod 2 || e.isAppOfArity ``Vjl.Contract.Library.bit 2 ||
       e.isAppOfArity ``Vjl.Contract.Library.lsbBits 3 || e.isAppOfArity ``Vjl.Contract.Library.bits 3 ||
       e.isAppOfArity ``Vjl.Contract.Library.msbBits 3 ||
       e.isAppOfArity ``Vjl.Contract.Library.reverseBits 2 || e.isAppOfArity ``Vjl.Contract.Library.popcount 1 ||
       e.isFVar || powAtom e) then acc.push e else acc
  match e with
  | .app f a => rangeAtoms a (rangeAtoms f acc)
  | _ => acc

def positiveLit? (e : Lean.Expr) : Option Int :=
  match e.consumeMData.int? with
  | some k => if 0 < k then some k else none
  | none => none

def decideProof? (p : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let some inst ← (try synthInstance? (mkApp (mkConst ``Decidable) p) catch _ => pure none) | return none
  let some r ← bounded? 200 (withTransparency .default (whnf (mkApp2 (mkConst ``Decidable.decide) p inst)))
    | return none
  unless r.isConstOf ``Bool.true do return none
  return some (mkApp3 (mkConst ``of_decide_eq_true) p inst
    (mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.true)))

def atomFacts (atom : Lean.Expr) : M (Array (Lean.Expr × Lean.Expr)) := do
  let facts := (← read).facts
  let mut out := #[]
  if atom.isAppOfArity ``Vjl.idx 4 then
    let xs := atom.getArg! 2
    for (pf, ty) in facts do
      if let some t ← elementBound? ty xs then
        let h := mkAppN (mkConst ``idx_inRange) #[t, xs, pf, atom.getArg! 3]
        out := out.push (h, ← inferType h)
  else if atom.isFVar then
    unless isIntExpr (← inferType atom) do return out
    for (hm, m) in facts do
      let m := m.consumeMData
      unless m.isAppOfArity ``Membership.mem 5 && m.getArg! 4 == atom do continue
      let xs := m.getArg! 3
      for (pf, ty) in facts do
        if let some t ← elementBound? ty xs then
          let h := mkAppN (mkConst ``mem_inRange) #[t, xs, pf, atom, hm]
          out := out.push (h, ← inferType h)
  else if atom.isAppOfArity ``Vjl.Contract.Library.bit 2 then
    let h := mkApp2 (mkConst ``bit_bounds) (atom.getArg! 0) (atom.getArg! 1)
    out := out.push (h, ← inferType h)
  else if atom.isAppOfArity ``Vjl.Contract.Library.bits 3 then
    let h := mkApp3 (mkConst ``bits_bounds) (atom.getArg! 0) (atom.getArg! 1) (atom.getArg! 2)
    out := out.push (h, ← inferType h)
  else if atom.isAppOfArity ``Vjl.Contract.Library.reverseBits 2 then
    let h := mkApp2 (mkConst ``reverseBits_bounds) (atom.getArg! 0) (atom.getArg! 1)
    out := out.push (h, ← inferType h)
  else if atom.isAppOfArity ``Vjl.Contract.Library.popcount 1 then
    let h := mkApp (mkConst ``popcount_nonneg) (atom.getArg! 0)
    out := out.push (h, ← inferType h)
  else if atom.isAppOfArity ``Vjl.Contract.Library.msbBits 3 then
    let h := mkApp3 (mkConst ``msbBits_bounds) (atom.getArg! 0) (atom.getArg! 1) (atom.getArg! 2)
    out := out.push (h, ← inferType h)
  else if atom.isAppOfArity ``Vjl.Contract.Library.lsbBits 3 then
    let h := mkApp3 (mkConst ``lsbBits_bounds) (atom.getArg! 0) (atom.getArg! 1) (atom.getArg! 2)
    out := out.push (h, ← inferType h)
  else if powAtom atom then
    let b := atom.getArg! 4
    let some hb ← decideProof? (← mkAppM ``LE.le #[toExpr (1 : Int), b]) | return out
    let h := mkApp3 (mkConst ``one_le_pow_lit) b hb (atom.getArg! 5)
    out := out.push (h, ← inferType h)
  else if atom.isAppOfArity ``Vjl.IntTy.wrap 2 then
    let t := atom.getArg! 0
    let x := (atom.getArg! 1).consumeMData
    let h := mkApp2 (mkConst ``Vjl.IntTy.wrap_bounds) t x
    out := out.push (h, ← inferType h)
    if x.isAppOfArity ``Vjl.BitOp.apply 4 && (x.getArg! 1).consumeMData.isConstOf ``Vjl.BitOp.and then
      for (left, lit, other) in [(false, x.getArg! 3, x.getArg! 2), (true, x.getArg! 2, x.getArg! 3)] do
        let some c := lit.consumeMData.int? | continue
        unless 0 ≤ c do continue
        let some h0 ← decideProof? (← mkAppM ``LE.le #[toExpr (0 : Int), lit]) | continue
        let some h1 ← decideProof? (← mkAppM ``LE.le #[lit, mkApp (mkConst ``Vjl.IntTy.max) t]) | continue
        let h := if left then mkAppN (mkConst ``wrap_and_facts_left) #[t, lit, other, h0, h1]
          else mkAppN (mkConst ``wrap_and_facts) #[t, other, lit, h0, h1]
        out := out.push (h, ← inferType h)
  else
    let k := atom.getArg! 1
    if (positiveLit? k).isSome then
      let some hk ← decideProof? (← mkAppM ``LT.lt #[toExpr (0 : Int), k]) | return out
      let lemma := if atom.isAppOfArity ``Int.fdiv 2 then ``fdiv_facts
        else if atom.isAppOfArity ``Int.fmod 2 then ``fmod_facts else ``tdiv_facts
      let h := mkAppN (mkConst lemma) #[atom.getArg! 0, k, hk]
      out := out.push (h, ← inferType h)
  return out

partial def idxSubterms (e : Lean.Expr) (acc : Array Lean.Expr) : Array Lean.Expr :=
  let e := e.consumeMData
  let acc := if !e.hasLooseBVars && e.isAppOfArity ``Vjl.idx 4 && !acc.contains e then acc.push e else acc
  match e with
  | .app f a => idxSubterms a (idxSubterms f acc)
  | _ => acc

def quantColl? (ty : Lean.Expr) : Option Lean.Expr :=
  match ty.consumeMData with
  | .forallE _ _ b _ =>
    match b.consumeMData with
    | .forallE _ m _ _ =>
      let m := m.consumeMData
      if m.isAppOfArity ``Membership.mem 5 && (m.getArg! 4).consumeMData == .bvar 0 &&
          !(m.getArg! 3).hasLooseBVars then some (m.getArg! 3) else none
    | _ => none
  | _ => none

partial def defaultProof? (p : Lean.Expr) : MetaM (Option Lean.Expr) := do
  let p ← whnfR (← instantiateMVars p)
  if p.isConstOf ``True then return some (mkConst ``True.intro)
  if p.isAppOfArity ``And 2 then
    let some a ← defaultProof? (p.getArg! 0) | return none
    let some b ← defaultProof? (p.getArg! 1) | return none
    return some (mkApp4 (mkConst ``And.intro) (p.getArg! 0) (p.getArg! 1) a b)
  if p.isAppOfArity ``Vjl.IntTy.InRange 2 then
    let h := mkApp (mkConst ``inRange_zero) (p.getArg! 0)
    if (← bounded? 50 (withTransparency .default (isDefEq (← inferType h) p))) == some true then return some h
  if let .forallE _ d (.forallE _ _ body _) _ := p then
    unless body.hasLooseBVar 0 do
      let h ← mkAppOptM ``forall_mem_nil' #[d, Lean.mkLambda `x .default d (body.lowerLooseBVars 1 1)]
      if (← bounded? 50 (withTransparency .default (isDefEq (← inferType h) p))) == some true then return some h
  decideProof? p

def sliceBase? (coll : Lean.Expr) : Option (Name × Lean.Expr × Lean.Expr × Lean.Expr) :=
  let c := coll.consumeMData
  if c.isAppOfArity ``Vjl.slice 4 then some (``forall_mem_slice, c.getArg! 1, c.getArg! 2, c.getArg! 3)
  else if c.isAppOfArity ``Vjl.Contract.Library.slice 4 then
    some (``forall_mem_library_slice, c.getArg! 1, c.getArg! 2, c.getArg! 3)
  else none

def typingInstances (p : Lean.Expr) : M (Array (Lean.Expr × Lean.Expr)) := do
  let facts := (← read).facts
  let mut quants : Array (Lean.Expr × Lean.Expr) := #[]
  for (pf, ty) in facts do
    if (quantColl? ty).isSome then quants := quants.push (pf, ty)
  if quants.isEmpty then return #[]
  let mut subjects := idxSubterms p #[]
  let mut mems : Array (Lean.Expr × Lean.Expr × Lean.Expr) := #[]
  for (pf, ty) in facts do
    let t := ty.consumeMData
    if t.isAppOfArity ``Membership.mem 5 && !t.hasLooseBVars then
      mems := mems.push (pf, t.getArg! 4, t.getArg! 3)
      subjects := idxSubterms (t.getArg! 3) subjects
  subjects := subjects.qsort (·.approxDepth < ·.approxDepth)
  let same (a b : Lean.Expr) : MetaM Bool := do
    if a == b then return true
    return (← bounded? 20 (withReducible (isDefEq a b))) == some true
  let mut out : Array (Lean.Expr × Lean.Expr) := #[]
  for s in subjects do
    let xs := s.getArg! 2
    for (pf, ty) in quants do
      let some coll := quantColl? ty | continue
      unless ← same coll xs do continue
      let .forallE n d b _ := ty.consumeMData | continue
      let .forallE _ _ inner _ := b.consumeMData | continue
      if inner.hasLooseBVar 0 then continue
      let P := Lean.mkLambda n .default d (inner.lowerLooseBVars 1 1)
      let inst := s.getArg! 1
      let some dflt ← (try some <$> mkAppOptM ``Inhabited.default #[d, inst] catch _ => pure none) | continue
      let some hd ← defaultProof? (P.beta #[dflt]) | continue
      let some h ← (try some <$> mkAppOptM ``forall_mem_idx #[d, inst, P, xs, pf, hd, s.getArg! 3] catch _ => pure none)
        | continue
      let fs ← factsOf h (← instantiateMVars (← inferType h)).headBeta
      out := out ++ fs
      for f in fs do
        if (quantColl? f.2).isSome then quants := quants.push f
  for (hm, a, coll) in mems do
    let mut found := false
    for (pf, ty) in quants do
      let some c := quantColl? ty | continue
      unless ← same c coll do continue
      let h := mkApp2 pf a hm
      out := out ++ (← factsOf h (← instantiateMVars (← inferType h)).headBeta)
      found := true
    unless found do
      let some (lemma, base, lo, hi) := sliceBase? coll | continue
      for (pf, ty) in quants do
        let some c := quantColl? ty | continue
        unless ← same c base do continue
        let some q ← (try some <$> mkAppM lemma #[pf, lo, hi] catch _ => pure none) | continue
        let h := mkApp2 q a hm
        out := out ++ (← factsOf h (← instantiateMVars (← inferType h)).headBeta)
  return out.filter fun (_, ty) => arithmetic ty

def factKey (p : Lean.Expr) (facts : Array (Lean.Expr × Lean.Expr)) : UInt64 :=
  facts.foldl (fun h (_, ty) => mixHash h ty.hash) p.hash

def rangeProve? (p : Lean.Expr) : M (Option Lean.Expr) := do
  if p.hasMVar || p.hasLooseBVars then return none
  let facts := (← read).facts
  let key := factKey p facts
  if let some ref := (← read).failures then
    if (← ref.get).contains key then return none
  let mut hyps : Array (Lean.Expr × Lean.Expr) := #[]
  for (pf, ty) in facts do
    if arithmetic ty then hyps := hyps.push (pf, ty)
  for atom in rangeAtoms p #[] do
    hyps := hyps ++ (← atomFacts atom)
  hyps := hyps ++ (← typingInstances p)
  let mut extra : Array Lean.Expr := #[]
  for (_, ty) in hyps do
    extra := rangeAtoms ty extra
  for atom in extra do
    unless (rangeAtoms p #[]).contains atom || atom.isFVar do
      hyps := hyps ++ (← atomFacts atom)
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let msgs ← Core.getMessageLog
  let ok ← bounded? 2000 do
    let gs ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run m.mvarId! do
      let mut kept : Array FVarId := #[]
      for (pf, ty) in hyps do
        let g ← getMainGoal
        let g' ← g.note `fact pf ty
        kept := kept.push g'.1
        replaceMainGoal [g'.2]
      let mut g ← getMainGoal
      for d in (← g.getDecl).lctx do
        if d.isImplementationDetail || kept.contains d.fvarId then continue
        if ← isProp d.type then g ← g.tryClear d.fvarId
      replaceMainGoal [g]
      evalTactic (← `(tactic| ((try simp only [Vjl.IntTy.InRange, Vjl.IntTy.min, Vjl.IntTy.max, Vjl.IntTy.bits,
          Vjl.IntTy.signed, reduceIte, Bool.false_eq_true, Nat.reducePow, Nat.reduceSub, Int.reducePow,
          Int.reduceNeg, Int.reduceSub, Int.reduceAdd, Int.reduceMul, Int.reduceToNat] at *) <;> lia))))
    pure (gs.isEmpty && !(← instantiateMVars m).hasSorry)
  Core.setMessageLog msgs
  if ok == some true then return some (← instantiateMVars m)
  if let some ref := (← read).failures then ref.modify (·.insert key)
  return none

partial def prove? (p : Lean.Expr) : M (Option Lean.Expr) := do
  let p := (← instantiateMVars p).consumeMData
  if p.isConstOf ``True then return some (mkConst ``True.intro)
  if let some items := conjItems? p then
    if items.isEmpty then return some (mkConst ``True.intro)
  if boundsAtom p then
    if let some h ← fromFacts? p then return some h
  if p.isAppOfArity ``And 2 then
    let some a ← prove? (p.getArg! 0) | return none
    let some b ← prove? (p.getArg! 1) | return none
    return some (mkApp4 (mkConst ``And.intro) (p.getArg! 0) (p.getArg! 1) a b)
  if let .forallE n d b _ := p then
    if (quantColl? p).isSome then
      if let some h ← fromFacts? p then return some h
    if ← isProp d then
      return ← withHyp n d fun h => do
        let some q ← prove? (b.instantiate1 h) | return none
        return some (← mkLambdaFVars #[h] q)
    else
      return ← withLocalDeclD n d fun x => do
        let some q ← prove? (b.instantiate1 x) | return none
        return some (← mkLambdaFVars #[x] q)
  if let some r := isRefl? p then return some r
  if let some h ← closedDecide? p then return some h
  if rangeShape p then return ← rangeProve? p
  if let some (.str _ "ok") := p.getAppFn.constName? then
    if let some q ← unfoldDefinition? p then
      if let some h ← prove? q then return some (← mkExpectedTypeHint h p)
  return none

partial def discharge (h : Lean.Expr) : M (Option Lean.Expr) := do
  let ty ← whnfR (← inferType h)
  let .forallE _ d _ _ := ty | return some h
  unless ← isProp d do return some h
  let d ← instantiateMVars d
  if let some pd ← fromFacts? d then return ← discharge (mkApp h pd)
  let some pd ← prove? d | return none
  discharge (mkApp h pd)

def dropTrivial (ds : Array Lean.Expr) : M (Array Lean.Expr × Option Lean.Expr) := do
  let mut cur := ds
  let mut pf : Option Lean.Expr := none
  let mut i := cur.size
  while i > 0 do
    i := i - 1
    let item := cur[i]!
    if let some hp ← prove? item then
      let pre := cur.extract 0 i
      let post := cur.extract (i + 1) cur.size
      let step := mkApp4 (mkConst ``conj_drop) (← propList pre) (← propList post) item hp
      pf ← match pf with
        | none => pure (some step)
        | some p => pure (some (mkApp5 (mkConst ``Iff.trans) (← conjOf ds) (← conjOf (pre ++ #[item] ++ post))
            (← conjOf (pre ++ post)) p step))
      cur := pre ++ post
  return (cur, pf)

def normVal (r : Val) : M Val := do
  let (ds, pf?) ← dropTrivial r.ds
  match pf? with
  | none => return r
  | some p => finishVal (← mkAppOptM ``sum_defined #[none, none, r.v, none, ← conjOf ds, r.pf, p])

def normPred (r : Pred) : M Pred := do
  let some items := conjItems? r.d | return r
  let (ds, pf?) ← dropTrivial items
  match pf? with
  | none => return r
  | some p => finishPred (← mkAppOptM ``psum_defined #[none, r.t, r.f, r.d, ← conjOf ds, r.pf, p])

def atomVal (o : Lean.Expr) : MetaM Val := do
  let ty ← whnfR (← inferType o)
  let α := ty.appArg!
  finishVal (mkApp2 (mkConst ``sum_atom) α o)

partial def projNorm (e : Lean.Expr) : MetaM Lean.Expr := do
  let e := e.headBeta.consumeMData
  if let .proj _ i s := e then
    let s ← projNorm s
    if let some c := s.getAppFn.constName? then
      if let some (.ctorInfo ci) := (← getEnv).find? c then
        if s.getAppNumArgs == ci.numParams + ci.numFields then
          return ← projNorm (s.getArg! (ci.numParams + i))
    return e
  let .const n _ := e.getAppFn | return e
  let some info ← getProjectionFnInfo? n | return e
  let args := e.getAppArgs
  unless args.size == info.numParams + 1 do return e
  let s ← projNorm args[info.numParams]!
  if s.getAppFn.isConstOf info.ctorName then
    let ci ← getConstInfoCtor info.ctorName
    if s.getAppNumArgs == ci.numParams + ci.numFields then
      return ← projNorm (s.getArg! (info.numParams + info.i))
  return mkAppN e.getAppFn (args.set! info.numParams s)

def opEq? (e : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr)) := do
  let e := e.consumeMData
  let .const n _ := e.getAppFn | return none
  unless [``IntOp.apply, ``FloatUnary.apply, ``bitResult, ``Relation.apply, ``BoolOp.apply,
      ``FloatBinary.apply].contains n do return none
  if n == ``bitResult && e.getAppNumArgs == 4 then
    let op := (e.getArg! 1).consumeMData
    let some c := op.getAppFn.constName? | return none
    let lemma := match c with
      | ``BitOp.and => some ``bitResult_and
      | ``BitOp.or => some ``bitResult_or
      | ``BitOp.xor => some ``bitResult_xor
      | ``BitOp.shl => some ``bitResult_shl
      | ``BitOp.lshr => some ``bitResult_lshr
      | ``BitOp.ashr => some ``bitResult_ashr
      | _ => none
    let some l := lemma | return none
    let pf := mkApp3 (mkConst l) (e.getArg! 0) (e.getArg! 2) (e.getArg! 3)
    let ty ← inferType pf
    return some (ty.getArg! 2, pf)
  let some eqs ← getEqnsFor? n | return none
  for eqn in eqs do
    let info ← getConstInfo eqn
    let (ms, _, body) ← forallMetaTelescopeReducing info.type
    unless body.isAppOfArity ``Eq 3 do continue
    let s ← saveState
    if ← withReducible (isDefEq (body.getArg! 1) e) then
      let rhs ← instantiateMVars (body.getArg! 2)
      let pf ← instantiateMVars (mkAppN (mkConst eqn) ms)
      if !rhs.hasMVar && !pf.hasMVar then
        let rhs' ← whnfCore rhs
        if rhs' != rhs then
          return some (rhs', ← mkExpectedTypeHint pf (← mkEq e rhs'))
        return some (rhs, pf)
    s.restore
  return none

def denoteEq? (o : Lean.Expr) : M (Option (Lean.Expr × Lean.Expr)) := do
  let e := (o.getArg! 1).consumeMData
  let some c := e.getAppFn.constName? | return none
  let some (_, eqn) := (← read).eqns.find? (·.1 == c) | return none
  let info ← getConstInfo eqn
  let (ms, _, body) ← forallMetaTelescopeReducing info.type
  unless body.isAppOfArity ``Eq 3 do return none
  unless ← isDefEq (body.getArg! 1) o do return none
  let rhs ← instantiateMVars (body.getArg! 2)
  let pf ← instantiateMVars (mkAppN (mkConst eqn) ms)
  if pf.hasMVar || rhs.hasMVar then return none
  return some (rhs, pf)

def projAll (e : Lean.Expr) : MetaM Lean.Expr :=
  Meta.transform e (post := fun x => do return .done (← projNorm x))

def specBase? (o : Lean.Expr) : MetaM (Option (Name × Array Lean.Expr)) := do
  let .const n _ := o.getAppFn | return none
  let .str base "meaning" := n | return none
  return some (base, ← o.getAppArgs.mapM projNorm)

def measureValue (m : Lean.Expr) : MetaM Lean.Expr := do
  let m := m.headBeta.consumeMData
  match m.getAppFn with
  | .const n _ =>
    if let .str _ "measure" := n then
      if let some m' ← unfoldDefinition? m then return m'.headBeta
    return m
  | _ => return m

def runLia (goal : Lean.Expr) (facts : Array (Lean.Expr × Lean.Expr)) : MetaM (Option Lean.Expr) := do
  let m ← mkFreshExprSyntheticOpaqueMVar goal
  let msgs ← Core.getMessageLog
  let ok ← bounded? 4000 do
    let gs ← Lean.Elab.Term.TermElabM.run' (Lean.Elab.Tactic.run m.mvarId! do
      for (pf, ty) in facts do
        let g ← getMainGoal
        let g' ← g.note `fact pf ty
        replaceMainGoal [g'.2]
      evalTactic (← `(tactic| vjl_division_facts))
      evalTactic (← `(tactic| first
        | lia
        | (simp only [List.length_append, List.length_cons, List.length_nil, List.length_singleton,
            Vjl.length_slice, Vjl.length_irange] at *; lia))))
    pure gs.isEmpty
  Core.setMessageLog msgs
  if ok == some true then return some (← instantiateMVars m) else return none

def decideOf? (v : Lean.Expr) : MetaM (Option (Lean.Expr × Lean.Expr × Option Lean.Expr)) := do
  let v := v.consumeMData
  if v.isAppOfArity ``Decidable.decide 2 then return some (v.getArg! 0, v.getArg! 1, none)
  let some (v', h) ← opEq? v | return none
  let v' := v'.consumeMData
  if v'.isAppOfArity ``Decidable.decide 2 then return some (v'.getArg! 0, v'.getArg! 1, some h)
  return none

def rewriteValue (r : Val) (h : Option Lean.Expr) : MetaM Val := do
  match h with
  | none => return r
  | some h => finishVal (← mkAppOptM ``sum_value #[none, none, none, none, none, r.pf, h])

def denoteOf (α e : Lean.Expr) : Lean.Expr := mkApp2 (mkConst ``Vjl.Contract.Expr.denote) α e

mutual

partial def sumOf (o : Lean.Expr) : M Val := do
  let o := o.headBeta.consumeMData
  let args := o.getAppArgs
  let .const n _ := o.getAppFn | atomVal o
  if n == ``Vjl.Contract.Expr.denote && args.size == 2 then
    let some (rhs, heq) ← denoteEq? o | return ← atomVal o
    let r ← sumOf rhs
    return ← finishVal (mkAppN (mkConst ``sum_eq) #[args[0]!, o, rhs, r.v, ← conjOf r.ds, heq, r.pf])
  if n == ``Outcome.bind && args.size == 4 then
    let a ← sumOf args[2]!
    let body := (mkApp args[3]! a.v).headBeta
    let b ← sumOf (← if a.v.consumeMData.isAppOf ``Prod.mk then projAll body else pure body)
    return ← finishVal (mkAppN (mkConst ``sum_bind) #[args[0]!, args[1]!, args[2]!, args[3]!, a.v, b.v,
      ← propList a.ds, ← propList b.ds, a.pf, b.pf])
  if n == ``Outcome.pure && args.size == 2 then
    let v := args[1]!
    let r ← finishVal (mkApp2 (mkConst ``sum_pure) args[0]! v)
    if let some (_, h) ← opEq? v then
      return ← rewriteValue r (some h)
    return r
  if n == ``Outcome.checked && args.size == 4 then
    let p := args[2]!
    if let some hp ← prove? p then
      return ← finishVal (mkAppN (mkConst ``sum_checked_true) #[args[0]!, args[1]!, p, args[3]!, hp])
    return ← finishVal (mkAppN (mkConst ``sum_checked) #[args[0]!, args[1]!, p, args[3]!])
  if n == ``Outcome.branch && args.size == 4 then
    let α := args[0]!
    let c ← psumOf args[1]!
    let some inst ← (try synthInstance? (mkApp (mkConst ``Decidable) c.t) catch _ => pure none)
      | return ← atomVal o
    let x := args[2]!
    let y := args[3]!
    let unit := mkConst ``Unit.unit
    let (ra, ha) ← withHyp `h c.t fun h => do
      let r ← sumOf (mkApp x unit).headBeta
      return (r, ← mkLambdaFVars #[h] r.pf)
    let (rb, hb) ← withHyp `h (mkNot c.t) fun h => do
      let r ← sumOf (mkApp y unit).headBeta
      return (r, ← mkLambdaFVars #[h] r.pf)
    if ra.v.hasLooseBVars || rb.v.hasLooseBVars then return ← atomVal o
    if rb.ds.size == 1 && rb.ds[0]!.consumeMData.isConstOf ``False then
      return ← normVal (← finishVal (mkAppN (mkConst ``sum_branch_undefined) #[α, args[1]!, x, y, c.t, c.f, c.d,
        inst, ra.v, rb.v, ← propList ra.ds, c.pf, ha, hb]))
    let r ← finishVal (mkAppN (mkConst ``sum_branch) #[α, args[1]!, x, y, c.t, c.f, c.d, inst, ra.v, rb.v,
      ← propList ra.ds, ← propList rb.ds, c.pf, ha, hb])
    return ← normVal r
  if n == ``Outcome.truthValue && args.size == 1 then
    let c ← psumOf args[0]!
    let some inst ← (try synthInstance? (mkApp (mkConst ``Decidable) c.t) catch _ => pure none)
      | return ← atomVal o
    return ← normVal (← finishVal (mkAppN (mkConst ``sum_truthValue) #[args[0]!, c.t, c.f, c.d, inst, c.pf]))
  if n == ``Outcome.mapList && args.size == 4 then
    let α := args[0]!
    let vs := args[2]!
    let g := args[3]!
    let (V, D, hg) ← withLocalDeclD `x α fun x => do
      let mem ← mkAppM ``Membership.mem #[vs, x]
      withHyp `hx mem fun hx => do
        let r ← sumOf (mkApp g x).headBeta
        return (← mkLambdaFVars #[x] r.v, ← mkLambdaFVars #[x] (renderConj (← conjOf r.ds)),
          ← mkLambdaFVars #[x, hx] r.pf)
    let pf ← mkAppOptM ``sum_mapList #[α, none, vs, g, V, D, hg]
    return ← normVal (← finishVal pf)
  if n == ``ite && args.size == 5 then
    let c := args[1]!
    if let some hc ← measureLt? c then
      let r ← sumOf args[3]!
      let α := (← whnfR args[0]!).appArg!
      return ← finishVal (mkAppN (mkConst ``sum_ite_pos) #[α, c, args[2]!, args[3]!, args[4]!, r.v,
        ← conjOf r.ds, hc, r.pf])
    let c' ← instantiateMVars c
    let mut hc? ← fromFacts? c'
    if hc?.isNone then hc? ← prove? c'
    if let some hc := hc? then
      let r ← sumOf args[3]!
      let α := (← whnfR args[0]!).appArg!
      return ← finishVal (mkAppN (mkConst ``sum_ite_pos) #[α, c, args[2]!, args[3]!, args[4]!, r.v,
        ← conjOf r.ds, hc, r.pf])
    return ← atomVal o
  if let some (base, xs) ← specBase? o then
    let ev := base ++ `evaluation
    if (← getEnv).contains ev then
      if let some h ← discharge (mkAppN (← mkConstWithFreshMVarLevels ev) xs) then
        let ty ← whnfR (← inferType h)
        if ty.isAppOfArity ``Eq 3 then
          let rhs := (ty.getArg! 2).consumeMData
          if rhs.isAppOfArity ``Outcome.checked 4 then
            return ← normVal (← finishVal (mkAppN (mkConst ``sum_of_eval)
              #[rhs.getArg! 0, o, rhs.getArg! 1, rhs.getArg! 2, rhs.getArg! 3, h]))
  if let some (o', h) ← opEq? o then
    let r ← sumOf o'
    return ← finishVal (← mkAppOptM ``sum_eq #[none, o, o', r.v, none, h, r.pf])
  atomVal o

partial def measureLt? (c : Lean.Expr) : M (Option Lean.Expr) := do
  let c := c.consumeMData
  unless c.isAppOfArity ``LT.lt 4 do return none
  let some (x, a, hx) ← natOfValue? (← measureValue (c.getArg! 2)) | return none
  let some (y, b, hy) ← natOfValue? (← measureValue (c.getArg! 3)) | return none
  let goal ← mkAppM ``LT.lt #[mkApp (mkConst ``Int.toNat) a, mkApp (mkConst ``Int.toNat) b]
  let some pf ← runLia goal (← read).facts | return none
  return some (mkAppN (mkConst ``lt_of_values) #[x, y, a, b, hx, hy, pf])
where
  natOfValue? (e : Lean.Expr) : M (Option (Lean.Expr × Lean.Expr × Lean.Expr)) := do
    let e := e.consumeMData
    unless e.isAppOfArity ``Int.toNat 1 do return none
    let v := e.appArg!.consumeMData
    unless v.isAppOfArity ``Outcome.value 2 do return none
    let o := v.getArg! 1
    let r ← sumOf o
    unless r.ds.isEmpty do return none
    return some (o, r.v, mkAppN (mkConst ``Sum.value) #[mkConst ``Int, o, r.v, ← conjOf r.ds, r.pf])

partial def psumOf (o : Lean.Expr) : M Pred := do
  let o := o.headBeta.consumeMData
  let r ← psumRaw o
  let r ← normPred r
  let f := r.f.consumeMData
  if isTrueProp r.d && !(f.isAppOfArity ``Not 1 && f.appArg! == r.t) then
    return ← finishPred (mkAppN (mkConst ``psum_total) #[o, r.t, r.f, r.pf])
  return r

partial def truthOf (o : Lean.Expr) : M Pred := do
  let r ← sumOf o
  finishPred (mkAppN (mkConst ``psum_of_sum) #[o, r.v, ← propList r.ds, r.pf])

partial def decideLeaf (o : Lean.Expr) (r : Val) (p inst : Lean.Expr) (h : Option Lean.Expr) : M Pred := do
  let r ← rewriteValue r h
  let ds ← propList r.ds
  let p := p.consumeMData
  if p.isAppOfArity ``Membership.mem 5 then
    let s := (p.getArg! 3).consumeMData
    if s.isAppOfArity ``Vjl.irange 2 then
      return ← finishPred (mkAppN (mkConst ``psum_mem_irange)
        #[o, p.getArg! 4, s.getArg! 0, s.getArg! 1, inst, ds, r.pf])
  if p.isAppOfArity ``Eq 3 then
    let l := (p.getArg! 1).consumeMData
    let rr := (p.getArg! 2).consumeMData
    if rr.int? == some 0 && l.isAppOfArity ``Nat.cast 3 then
      let len := l.appArg!.consumeMData
      if len.isAppOfArity ``List.length 2 then
        return ← finishPred (mkAppN (mkConst ``psum_length_zero) #[len.getArg! 0, o, len.appArg!, inst, ds, r.pf])
    if l.isAppOfArity ``Int.fmod 2 && (l.getArg! 1).int? == some 2 then
      return ← finishPred (mkAppN (mkConst ``psum_parity) #[o, l.getArg! 0, rr, inst, ds, r.pf])
  finishPred (mkAppN (mkConst ``psum_decide) #[o, p, inst, ds, r.pf])

partial def leafOf (o : Lean.Expr) (e : Lean.Expr) : M Pred := do
  let r ← sumOf o
  let ctor := e.getAppFn.constName?
  let eargs := e.getAppArgs
  if ctor == some ``Vjl.Contract.Expr.floatBinary && eargs.size ≥ 3 then
    let opn := (eargs[eargs.size - 3]!).consumeMData.getAppFn.constName?
    let (b, h) ← match ← opEq? r.v with
      | some (b', h) => pure (b'.consumeMData, some h)
      | none => pure (r.v.consumeMData, none)
    if opn == some ``FloatBinary.ne then
      unless b.isAppOfArity ``not 1 do return ← truthOf o
      let r ← rewriteValue r h
      return ← finishPred (mkAppN (mkConst ``psum_not_bool) #[o, b.appArg!, ← propList r.ds, r.pf])
    if [``FloatBinary.eq, ``FloatBinary.lt, ``FloatBinary.le, ``FloatBinary.gt, ``FloatBinary.ge].any (some · == opn) then
      let r ← rewriteValue r h
      return ← finishPred (mkAppN (mkConst ``psum_bool) #[o, b, ← propList r.ds, r.pf])
    return ← truthOf o
  let some (p, inst, h) ← decideOf? r.v | truthOf o
  decideLeaf o r p inst h

partial def psumBody (o : Lean.Expr) : M (Option Pred) := do
  let some (base, xs) ← specBase? o | return none
  let eh := base ++ `eval_Holds
  let er := base ++ `eval_Refutes
  let ed := base ++ `eval_defined
  let env ← getEnv
  unless env.contains eh && env.contains er && env.contains ed do return none
  let some ht ← discharge (mkAppN (← mkConstWithFreshMVarLevels eh) xs) | return none
  let some hf ← discharge (mkAppN (← mkConstWithFreshMVarLevels er) xs) | return none
  let some hd ← discharge (mkAppN (← mkConstWithFreshMVarLevels ed) xs) | return none
  let tt ← whnfR (← inferType ht)
  let tf ← whnfR (← inferType hf)
  let td ← whnfR (← inferType hd)
  unless tt.isAppOfArity ``Iff 2 && tf.isAppOfArity ``Iff 2 && td.isAppOfArity ``Iff 2 do return none
  return some (← finishPred (mkAppN (mkConst ``psum_eval) #[o, tt.getArg! 1, tf.getArg! 1, td.getArg! 1, ht, hf, hd]))

partial def psumRaw (o : Lean.Expr) : M Pred := do
  let args := o.getAppArgs
  unless o.getAppFn.isConstOf ``Vjl.Contract.Expr.denote && args.size == 2 do
    if let some r ← psumBody o then return r
    return ← truthOf o
  let e := args[1]!.consumeMData
  let some c := e.getAppFn.constName? | truthOf o
  let ea := e.getAppArgs
  let den (x : Lean.Expr) : Lean.Expr := denoteOf (mkConst ``Bool) x
  if c == ``Vjl.Contract.Expr.boolean && ea.size == 2 then
    let b := ea[1]!.consumeMData
    if b.isConstOf ``Bool.true then return ← finishPred (mkConst ``psum_true)
    if b.isConstOf ``Bool.false then return ← finishPred (mkConst ``psum_false)
    return ← truthOf o
  if c == ``Vjl.Contract.Expr.not && ea.size == 2 then
    let a := ea[1]!
    if a.consumeMData.getAppFn.isConstOf ``Vjl.Contract.Expr.eq then
      let r ← sumOf (den a)
      if let some (p, inst, h) ← decideOf? r.v then
        let lhs := (p.consumeMData.getArg! 1).consumeMData
        let lengthZero := lhs.isAppOfArity ``Nat.cast 3 && (p.consumeMData.getArg! 2).int? == some 0
        if p.consumeMData.isAppOfArity ``Eq 3 && !lengthZero then
          let r ← rewriteValue r h
          return ← finishPred (mkAppN (mkConst ``psum_ne) #[a, p, inst, ← propList r.ds, r.pf])
    let pa ← psumOf (den a)
    return ← finishPred (mkAppN (mkConst ``psum_not) #[a, pa.t, pa.f, pa.d, pa.pf])
  if (c == ``Vjl.Contract.Expr.andThen || c == ``Vjl.Contract.Expr.orElse) && ea.size == 3 then
    let a := ea[1]!
    let b := ea[2]!
    let pa ← psumOf (den a)
    let total := isTrueProp pa.d
    let andThen := c == ``Vjl.Contract.Expr.andThen
    let hyp := if andThen then pa.t else if total then mkNot pa.t else pa.f
    let (pb, hb) ← withHyp `h hyp fun h => do
      let r ← psumOf (den b)
      return (r, ← mkLambdaFVars #[h] r.pf)
    if andThen then
      if total then
        return ← finishPred (mkAppN (mkConst ``psum_andThen_total) #[a, b, pa.t, pb.t, pb.f, pb.d, pa.pf, hb])
      return ← finishPred (mkAppN (mkConst ``psum_andThen) #[a, b, pa.t, pa.f, pa.d, pb.t, pb.f, pb.d, pa.pf, hb])
    if total then
      return ← finishPred (mkAppN (mkConst ``psum_orElse_total) #[a, b, pa.t, pb.t, pb.f, pb.d, pa.pf, hb])
    return ← finishPred (mkAppN (mkConst ``psum_orElse) #[a, b, pa.t, pa.f, pa.d, pb.t, pb.f, pb.d, pa.pf, hb])
  if c == ``Vjl.Contract.Expr.cond && ea.size == 5 then
    let cc := ea[2]!
    let a := ea[3]!
    let b := ea[4]!
    let pc ← psumOf (den cc)
    let total := isTrueProp pc.d
    let (pa, ha) ← withHyp `h pc.t fun h => do
      let r ← psumOf (den a)
      return (r, ← mkLambdaFVars #[h] r.pf)
    let b' := b.consumeMData
    if b'.getAppFn.isConstOf ``Vjl.Contract.Expr.undefined then
      return ← finishPred (mkAppN (mkConst ``psum_cond_undefined)
        #[cc, a, pc.t, pc.f, pc.d, pa.t, pa.f, pa.d, b'.appArg!, pc.pf, ha])
    let nh := if total then mkNot pc.t else pc.f
    let (pb, hb) ← withHyp `h nh fun h => do
      let r ← psumOf (den b)
      return (r, ← mkLambdaFVars #[h] r.pf)
    if total then
      return ← finishPred (mkAppN (mkConst ``psum_cond_total)
        #[cc, a, b, pc.t, pa.t, pa.f, pa.d, pb.t, pb.f, pb.d, pc.pf, ha, hb])
    return ← finishPred (mkAppN (mkConst ``psum_cond)
      #[cc, a, b, pc.t, pc.f, pc.d, pa.t, pa.f, pa.d, pb.t, pb.f, pb.d, pc.pf, ha, hb])
  if c == ``Vjl.Contract.Expr.scan && ea.size == 6 then
    let keep := ea[1]!.consumeMData
    let total := ea[2]!
    let lo := ea[3]!
    let hi := ea[4]!
    let g := ea[5]!
    let ra ← sumOf (denoteOf (mkConst ``Int) lo)
    let rb ← sumOf (denoteOf (mkConst ``Int) hi)
    let range := mkApp2 (mkConst ``Vjl.irange) ra.v rb.v
    let (T, F, D, hg, isTot) ← withLocalDeclD `x (mkConst ``Int) fun x => do
      let mem ← mkAppM ``Membership.mem #[range, x]
      withHyp `hx mem fun hx => do
        let r ← psumOf (den (mkApp g x).headBeta)
        return (← mkLambdaFVars #[x] r.t, ← mkLambdaFVars #[x] r.f, ← mkLambdaFVars #[x] r.d,
          ← mkLambdaFVars #[x, hx] r.pf, isTrueProp r.d)
    let xs ← propList ra.ds
    let ys ← propList rb.ds
    let all := keep.isConstOf ``Bool.true
    let name := if all then (if isTot then ``psum_scan_true_total else ``psum_scan_true)
      else (if isTot then ``psum_scan_false_total else ``psum_scan_false)
    let pf ← if isTot then
        mkAppOptM name #[total, lo, hi, g, ra.v, rb.v, xs, ys, T, ra.pf, rb.pf, hg]
      else mkAppOptM name #[total, lo, hi, g, ra.v, rb.v, xs, ys, T, F, D, ra.pf, rb.pf, hg]
    return ← finishPred pf
  if c == ``Vjl.Contract.Expr.letE && ea.size == 5 then
    let α := ea[1]!
    let x := ea[3]!
    let body := ea[4]!
    let rx ← sumOf (denoteOf α x)
    let pb ← psumOf (den (mkApp body rx.v).headBeta)
    return ← finishPred (mkAppN (mkConst ``psum_letE)
      #[α, x, body, rx.v, ← propList rx.ds, pb.t, pb.f, pb.d, rx.pf, pb.pf])
  if c == ``Vjl.Contract.Expr.call && ea.size == 7 then
    let α := ea[1]!
    let id := ea[3]!
    let g := ea[4]!
    let r := ea[5]!
    let a := ea[6]!
    let rx ← sumOf (denoteOf α a)
    let body ← projAll (mkApp g rx.v).headBeta
    if body.getAppFn.isConstOf ``Outcome.quantify then
      let ht := mkApp (mkConst ``Iff.refl) (mkApp (mkConst ``Outcome.Holds) o)
      let hf := mkApp (mkConst ``Iff.refl) (mkApp (mkConst ``Outcome.Refutes) o)
      let hd := mkApp (mkConst ``Iff.refl) (mkApp2 (mkConst ``Outcome.defined) (mkConst ``Bool) o)
      return ← finishPred (mkAppN (mkConst ``psum_eval) #[o, mkApp (mkConst ``Outcome.Holds) o,
        mkApp (mkConst ``Outcome.Refutes) o, mkApp2 (mkConst ``Outcome.defined) (mkConst ``Bool) o, ht, hf, hd])
    let pb ← match ← psumBody body with
      | some r => pure r
      | none => leafOf body body
    return ← finishPred (mkAppN (mkConst ``psum_call)
      #[α, id, g, r, a, rx.v, ← propList rx.ds, pb.t, pb.f, pb.d, rx.pf, pb.pf])
  if [``Vjl.Contract.Expr.relation, ``Vjl.Contract.Expr.eq, ``Vjl.Contract.Expr.member,
      ``Vjl.Contract.Expr.floatBinary].contains c then
    return ← leafOf o e
  truthOf o

end

def denoteEqns : MetaM (Array (Name × Name)) := do
  let some eqs ← getEqnsFor? ``Vjl.Contract.Expr.denote | return #[]
  let mut out := #[]
  for eqn in eqs do
    let info ← getConstInfo eqn
    let found ← forallTelescopeReducing info.type fun _ body => do
      unless body.isAppOfArity ``Eq 3 do return none
      let lhs := (body.getArg! 1).consumeMData
      unless lhs.getAppNumArgs == 2 do return none
      return (lhs.getArg! 1).getAppFn.constName?
    if let some c := found then out := out.push (c, eqn)
  return out

partial def sameStruct (a b : Lean.Expr) (deep : Bool := true) : MetaM Bool := do
  let a := a.consumeMData
  let b := b.consumeMData
  if a == b then return true
  match a, b with
  | .app f x, .app g y =>
    if a.getAppNumArgs == b.getAppNumArgs && a.getAppFn == b.getAppFn then
      return ← (a.getAppArgs.zip b.getAppArgs).allM fun (u, w) => sameStruct u w deep
    if ← sameStruct f g deep then
      if ← sameStruct x y deep then return true
    leaf a b
  | .forallE _ d1 b1 _, .forallE _ d2 b2 _ => return (← sameStruct d1 d2 deep) && (← sameStruct b1 b2 deep)
  | .lam _ d1 b1 _, .lam _ d2 b2 _ => return (← sameStruct d1 d2 deep) && (← sameStruct b1 b2 deep)
  | _, _ => leaf a b
where
  leaf (a b : Lean.Expr) : MetaM Bool := do
    if a.hasLooseBVars || b.hasLooseBVars then return false
    if deep then
      return (← bounded? 200 (withTransparency .default (isDefEq a b))) == some true
    return (← bounded? 20 (withReducible (isDefEq a b))) == some true

def sameTerm (a b : Lean.Expr) : MetaM Bool := do
  let a := renderConj (← instantiateMVars a)
  let b := (← instantiateMVars b).consumeMData
  if a == b then return true
  if ← sameStruct a b then
    trace[vjl.contract] "defeq: {a} =?= {b}"
    return true
  trace[vjl.contract] "differs: {a} =?= {b}"
  return false

partial def andAtoms (p : Lean.Expr) : Array Lean.Expr :=
  let p := p.consumeMData
  if p.isAppOfArity ``And 2 then andAtoms (p.getArg! 0) ++ andAtoms (p.getArg! 1)
  else if p.isConstOf ``True then #[] else #[p]

partial def andProjs (h p : Lean.Expr) : Array (Lean.Expr × Lean.Expr) :=
  let p := p.consumeMData
  if p.isAppOfArity ``And 2 then
    let a := p.getArg! 0
    let b := p.getArg! 1
    andProjs (mkApp3 (mkConst ``And.left) a b h) a ++ andProjs (mkApp3 (mkConst ``And.right) a b h) b
  else if p.isConstOf ``True then #[] else #[(p, h)]

partial def andBuild (p : Lean.Expr) (get : Lean.Expr → M (Option Lean.Expr)) : M (Option Lean.Expr) := do
  let p := p.consumeMData
  if p.isAppOfArity ``And 2 then
    let some a ← andBuild (p.getArg! 0) get | return none
    let some b ← andBuild (p.getArg! 1) get | return none
    return some (mkApp4 (mkConst ``And.intro) (p.getArg! 0) (p.getArg! 1) a b)
  if p.isConstOf ``True then return some (mkConst ``True.intro)
  get p

def sameHead (a b : Lean.Expr) : Bool :=
  let a := a.consumeMData
  let b := b.consumeMData
  match a, b with
  | .forallE .., .forallE .. => true
  | _, _ => a.getAppFn.isConst && a.getAppFn == b.getAppFn

mutual

partial def matchValue (x y : Lean.Expr) (fuel : Nat) : M (Option Lean.Expr) := do
  let x := x.consumeMData
  let y := y.consumeMData
  if ← sameStruct x y then return some (← mkEqRefl x)
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    unless x.isAppOfArity ``ite 5 && y.isAppOfArity ``ite 5 do return none
    let c := x.getArg! 1
    let c' := y.getArg! 1
    let some hc ← matchProp c c' fuel | return none
    let ha ← withHyp `h c' fun h => do
      let some e ← matchValue (x.getArg! 3) (y.getArg! 3) fuel | return none
      return some (← mkLambdaFVars #[h] e)
    let some ha := ha | return none
    let hb ← withHyp `h (mkNot c') fun h => do
      let some e ← matchValue (x.getArg! 4) (y.getArg! 4) fuel | return none
      return some (← mkLambdaFVars #[h] e)
    let some hb := hb | return none
    return some (mkAppN (mkConst ``ite_congr [← getLevel (x.getArg! 0)])
      #[x.getArg! 0, c, c', x.getArg! 3, x.getArg! 4, y.getArg! 3, y.getArg! 4, x.getArg! 2, y.getArg! 2,
        ← mkAppM ``propext #[hc], ha, hb])

partial def matchProp (a b : Lean.Expr) (fuel : Nat) : M (Option Lean.Expr) := do
  let a := a.consumeMData
  let b := b.consumeMData
  if ← sameStruct a b false then return some (mkApp (mkConst ``Iff.refl) a)
  match fuel with
  | 0 => return none
  | fuel + 1 =>
    if a.isAppOfArity ``And 2 || b.isAppOfArity ``And 2 then return ← matchConj a b fuel
    if a.isAppOfArity ``Eq 3 && b.isAppOfArity ``Eq 3 then
      let some h1 ← matchValue (a.getArg! 1) (b.getArg! 1) fuel | return none
      let some h2 ← matchValue (a.getArg! 2) (b.getArg! 2) fuel | return none
      let e ← mkCongr (← mkCongrArg (mkApp (mkConst ``Eq [← getLevel (a.getArg! 0)]) (a.getArg! 0)) h1) h2
      return some (← mkAppM ``iff_of_eq #[e])
    match a, b with
    | .forallE n d1 b1 _, .forallE _ d2 b2 _ =>
      if !b1.hasLooseBVars && !b2.hasLooseBVars then
        unless (← isProp d1) && (← isProp d2) do return none
        let some hd ← matchProp d1 d2 fuel | return none
        withHyp n d2 fun h => do
          let some hb ← matchProp b1 b2 fuel | return none
          return some (mkApp6 (mkConst ``imp_congr_ctx) d1 b1 d2 b2 hd (← mkLambdaFVars #[h] hb))
      else if ← sameStruct d1 d2 false then
        withLocalDeclD n d1 fun x => do
          let some hb ← matchProp (b1.instantiate1 x) (b2.instantiate1 x) fuel | return none
          return some (← mkAppM ``forall_congr' #[← mkLambdaFVars #[x] hb])
      else return none
    | _, _ =>
      if a.isAppOfArity ``Or 2 && b.isAppOfArity ``Or 2 then
        let some h1 ← matchProp (a.getArg! 0) (b.getArg! 0) fuel | return none
        let some h2 ← matchProp (a.getArg! 1) (b.getArg! 1) fuel | return none
        return some (← mkAppM ``or_congr #[h1, h2])
      if a.isAppOfArity ``Not 1 && b.isAppOfArity ``Not 1 then
        let some h ← matchProp a.appArg! b.appArg! fuel | return none
        return some (← mkAppM ``not_congr #[h])
      if a.isAppOfArity ``Exists 2 && b.isAppOfArity ``Exists 2 then
        let fa := (a.getArg! 1).consumeMData
        let fb := (b.getArg! 1).consumeMData
        let .lam n d _ _ := fa | return none
        return ← withLocalDeclD n d fun x => do
          let some h ← matchProp (fa.beta #[x]) (fb.beta #[x]) fuel | return none
          return some (← mkAppM ``exists_congr #[← mkLambdaFVars #[x] h])
      return none

partial def findAtom (q : Lean.Expr) (projs : Array (Lean.Expr × Lean.Expr)) (fuel : Nat) : M (Option Lean.Expr) := do
  for (p, h) in projs do
    if p == q then return some h
  for (p, h) in projs do
    if ← sameStruct p q false then return some h
  for (p, h) in projs do
    if sameHead p q then
      if let some e ← matchProp p q fuel then return some (mkApp4 (mkConst ``Iff.mp) p q e h)
  let mut extra := #[]
  for (p, h) in projs do
    extra := extra ++ (← factsOf h p)
  withReader (fun c => { c with facts := c.facts ++ extra }) do
    if let some h ← prove? q then return some h
    fromFacts? q

partial def matchConj (a b : Lean.Expr) (fuel : Nat) : M (Option Lean.Expr) := do
  let some mp ← withLocalDeclD `ha a fun ha => do
      let projs := andProjs ha a
      let some pb ← andBuild b (fun q => findAtom q projs fuel) | return none
      return some (← mkLambdaFVars #[ha] pb)
    | return none
  let some mpr ← withLocalDeclD `hb b fun hb => do
      let projs := andProjs hb b
      let some pa ← andBuild a (fun q => findAtom q projs fuel) | return none
      return some (← mkLambdaFVars #[hb] pa)
    | return none
  return some (mkApp4 (mkConst ``Iff.intro) a b mp mpr)

end

def isDenote (e : Lean.Expr) : Bool :=
  e.consumeMData.isAppOfArity ``Vjl.Contract.Expr.denote 2

def field? (e : Lean.Expr) (n : Name) (k : Nat) : Option Lean.Expr :=
  let e := e.consumeMData
  if e.isAppOfArity n k && isDenote e.appArg! then some e.appArg!.consumeMData else none

inductive Residual where
  | done
  | goal (g : MVarId)

def localFacts : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let mut out := #[]
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    if ← isProp d.type then out := out ++ (← factsOf d.toExpr d.type)
  return out

def run (k : M α) : MetaM α := do
  k.run { eqns := ← denoteEqns, facts := ← localFacts, failures := some (← IO.mkRef {}) }

def closeIff (g : MVarId) (h : Lean.Expr) (mine rhs : Lean.Expr) : MetaM Residual := do
  let lhs := (← instantiateMVars (← g.getType)).consumeMData.getArg! 0
  if ← sameTerm mine rhs then
    g.assign (mkApp5 (mkConst ``Iff.trans) lhs mine rhs h (mkApp (mkConst ``Iff.refl) rhs))
    return .done
  let rendered := renderConj (← instantiateMVars mine)
  if let some e ← run (matchProp rendered (← instantiateMVars rhs) 12) then
    trace[vjl.contract] "matched"
    g.assign (mkApp5 (mkConst ``Iff.trans) lhs mine rhs h e)
    return .done
  let rest ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Iff) mine rhs)
  g.assign (mkApp5 (mkConst ``Iff.trans) lhs mine rhs h rest)
  return .goal rest.mvarId!

def closeEq (g : MVarId) (h : Lean.Expr) (mine rhs : Lean.Expr) : MetaM Residual := do
  if ← sameTerm mine rhs then
    g.assign (← mkEqTrans h (← mkEqRefl rhs))
    return .done
  if let some e ← run (matchValue (← instantiateMVars mine) (← instantiateMVars rhs) 12) then
    trace[vjl.contract] "matched value"
    g.assign (← mkEqTrans h e)
    return .done
  let rest ← mkFreshExprSyntheticOpaqueMVar (← mkEq mine rhs)
  g.assign (← mkEqTrans h rest)
  return .goal rest.mvarId!

def structural (g : MVarId) : MetaM (Option Residual) := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``Iff 2 then
    let lhs := (t.getArg! 0).consumeMData
    let rhs := t.getArg! 1
    if let some o := field? lhs ``Outcome.Holds 1 then
      let p ← run (psumOf o)
      return some (← closeIff g (mkApp4 (mkConst ``PSum.holds) o p.t p.f p.d |>.app p.pf) p.t rhs)
    if let some o := field? lhs ``Outcome.Refutes 1 then
      let p ← run (psumOf o)
      return some (← closeIff g (mkApp4 (mkConst ``PSum.refutes) o p.t p.f p.d |>.app p.pf) p.f rhs)
    if let some o := field? lhs ``Outcome.defined 2 then
      let rhs' := rhs.consumeMData
      let (rhs, wrap) := if rhs'.isAppOfArity ``Eq 3 && (rhs'.getArg! 2).isConstOf ``Bool.true &&
            (rhs'.getArg! 1).consumeMData.isAppOfArity ``Decidable.decide 2 then
          ((rhs'.getArg! 1).consumeMData.getArg! 0, true)
        else (rhs, false)
      let g' ← if wrap then do
          let inner ← mkFreshExprSyntheticOpaqueMVar (mkApp2 (mkConst ``Iff) lhs rhs)
          g.assign (← mkAppM ``decide_true_iff #[inner])
          pure inner.mvarId!
        else pure g
      let ty ← whnfR (← inferType o)
      if ty.appArg!.isConstOf ``Bool then
        let p ← run (psumOf o)
        let hd := mkApp4 (mkConst ``PSum.defined) o p.t p.f p.d |>.app p.pf
        if ← sameTerm p.d rhs then
          g'.assign (mkApp5 (mkConst ``Iff.trans) lhs p.d rhs hd (mkApp (mkConst ``Iff.refl) rhs))
          return some .done
        if let some e ← run (matchProp (renderConj p.d) (← instantiateMVars rhs) 12) then
          g'.assign (mkApp5 (mkConst ``Iff.trans) lhs p.d rhs hd e)
          return some .done
      let v ← run (sumOf o)
      let mine := renderConj (← conjOf v.ds)
      let h ← mkExpectedTypeHint (mkAppN (mkConst ``Sum.defined) #[ty.appArg!, o, v.v, ← conjOf v.ds, v.pf])
        (mkApp2 (mkConst ``Iff) lhs mine)
      return some (← closeIff g' h mine rhs)
    if lhs.isAppOfArity ``Eq 3 && (lhs.getArg! 2).isConstOf ``Bool.true then
      let l := (lhs.getArg! 1).consumeMData
      let r := rhs.consumeMData
      if let some o := field? l ``Outcome.value 2 then
        if r.isAppOfArity ``Eq 3 && (r.getArg! 2).isConstOf ``Bool.true then
          let v ← run (sumOf o)
          let target := r.getArg! 1
          let e ← mkFreshExprSyntheticOpaqueMVar (← mkEq v.v target)
          g.assign (mkAppN (mkConst ``value_true_iff_of) #[o, v.v, target, ← conjOf v.ds, v.pf, e])
          if ← sameTerm v.v target then
            e.mvarId!.assign (← mkEqRefl target)
            return some .done
          return some (.goal e.mvarId!)
    return none
  if t.isAppOfArity ``Eq 3 then
    if let some o := field? (t.getArg! 1) ``Outcome.value 2 then
      let v ← run (sumOf o)
      let ty ← whnfR (← inferType o)
      return some (← closeEq g (mkAppN (mkConst ``Sum.value) #[ty.appArg!, o, v.v, ← conjOf v.ds, v.pf]) v.v (t.getArg! 2))
    return none
  if let some o := field? t ``Outcome.defined 2 then
    let ty ← whnfR (← inferType o)
    if ty.appArg!.isConstOf ``Bool then
      let p ← run (psumOf o)
      let hd := mkApp4 (mkConst ``PSum.defined) o p.t p.f p.d |>.app p.pf
      let d := renderConj p.d
      if let some pd ← run (prove? d) then
        g.assign (mkApp4 (mkConst ``Iff.mpr) t p.d hd pd)
        return some .done
      let rest ← mkFreshExprSyntheticOpaqueMVar d
      g.assign (mkApp4 (mkConst ``Iff.mpr) t p.d hd rest)
      return some (.goal rest.mvarId!)
    let v ← run (sumOf o)
    let d ← conjOf v.ds
    if v.ds.isEmpty then
      g.assign (mkAppN (mkConst ``defined_of) #[ty.appArg!, o, v.v, d, v.pf, mkConst ``True.intro])
      return some .done
    let rest ← mkFreshExprSyntheticOpaqueMVar (renderConj d)
    g.assign (mkAppN (mkConst ``defined_of) #[ty.appArg!, o, v.v, d, v.pf, rest])
    return some (.goal rest.mvarId!)
  return none

def validated (g : MVarId) (k : MetaM (Option Residual)) : MetaM (Option Residual) := g.withContext do
  let ty ← instantiateMVars (← g.getType)
  let some r ← k | return none
  let pf ← instantiateMVars (mkMVar g)
  let ok ← bounded? 20000 (withTransparency .default do
    try
      Meta.check pf
      isDefEq (← inferType pf) ty
    catch e =>
      trace[vjl.contract] "check: {e.toMessageData}"
      pure false)
  unless ok == some true do
    trace[vjl.contract] "proof rejected"
    return none
  return some r

def contractLimit : CoreM Nat := do
  let n := vjl.contractBudget.get (← getOptions) * 1000
  let c ← readThe Core.Context
  let used := (← IO.getNumHeartbeats) - c.initHeartbeats
  return max 1 (if c.maxHeartbeats == 0 then n else min n (c.maxHeartbeats - min used c.maxHeartbeats))

def runFallback (fallback : TSyntax `tactic) : TacticM Unit := do
  let g ← getMainGoal
  let n ← contractLimit
  tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := n }) (Core.withCurrHeartbeats (evalTactic fallback)))
    fun e => do
      unless e.isMaxHeartbeat do throw e
      throwError "vjl_contract_semantics: the simplification fallback exhausted vjl.contractBudget on{indentExpr (← g.getType)}"

def withFallback (fallback : TSyntax `tactic) : TacticM Unit := withMainContext do
  let g ← getMainGoal
  let s ← saveState
  let n ← contractLimit
  let r ← tryCatchRuntimeEx (withTheReader Core.Context (fun c => { c with maxHeartbeats := n })
      (Core.withCurrHeartbeats (validated g (structural g)))) fun e => do
    trace[vjl.contract] "structural failed: {e.toMessageData}"
    pure none
  match r with
  | some .done =>
    replaceMainGoal []
    return
  | some (.goal g') =>
    trace[vjl.contract] "residual: {g'}"
    replaceMainGoal [g']
    let ok ← try runFallback fallback; pure (← getUnsolvedGoals).isEmpty catch _ => pure false
    if ok then return
    trace[vjl.contract] "residual failed"
  | none => trace[vjl.contract] "not structural: {g}"
  s.restore
  runFallback fallback

partial def typedFacts (pf ty : Lean.Expr) (depth : Nat := 0) : MetaM (Array (Lean.Expr × Lean.Expr)) := do
  let ty ← instantiateMVars ty
  let mut out := #[(pf, ty)]
  if depth > 16 then return out
  if ty.consumeMData.isAppOfArity ``Vjl.IsVecVec 8 then
    let h ← mkAppM ``IsVecVec.forall_ok #[pf]
    out := out.push (h, ← inferType h)
  let t ← whnfD ty
  if t.isAppOfArity ``And 2 then
    let a := t.getArg! 0
    let b := t.getArg! 1
    out := out ++ (← typedFacts (mkApp3 (mkConst ``And.left) a b pf) a (depth + 1))
    out := out ++ (← typedFacts (mkApp3 (mkConst ``And.right) a b pf) b (depth + 1))
  return out

partial def typedProve (facts : Array (Lean.Expr × Lean.Expr)) (g : Lean.Expr) (fuel : Nat) :
    MetaM (Option Lean.Expr) := do
  let g ← instantiateMVars g
  for (pf, ty) in facts do
    if (← bounded? 200 (withTransparency .default (isDefEq ty g))) == some true then return some pf
  if fuel == 0 then return none
  let g' ← whnfR g
  if g'.isConstOf ``True then return some (mkConst ``True.intro)
  if g'.isAppOfArity ``And 2 then
    let some a ← typedProve facts (g'.getArg! 0) (fuel - 1) | return none
    let some b ← typedProve facts (g'.getArg! 1) (fuel - 1) | return none
    return some (mkApp4 (mkConst ``And.intro) (g'.getArg! 0) (g'.getArg! 1) a b)
  let some xs := quantColl? g' | return none
  let .forallE n d b _ := g' | return none
  withLocalDeclD n d fun x => do
    let .forallE hn hd hb _ := b.instantiate1 x | return none
    withLocalDeclD hn hd fun hx => do
      let mut extra := #[]
      for (pf, ty) in facts do
        let some ys := quantColl? ty | continue
        unless (← bounded? 200 (withTransparency .default (isDefEq ys xs))) == some true do continue
        let p := mkApp2 pf x hx
        extra := extra ++ (← typedFacts p (← instantiateMVars (← inferType p)).headBeta)
      let some q ← typedProve (facts ++ extra) (hb.instantiate1 hx) (fuel - 1) | return none
      return some (← mkLambdaFVars #[x, hx] q)

end Vjl.Contract.Eval

syntax (name := typedTac) "vjl_typed" : tactic

open Lean Elab Tactic in
@[tactic typedTac] def evalTyped : Tactic := fun _ => do
  let g ← getMainGoal
  g.withContext do
    let mut facts := #[]
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      if ← Meta.isProp d.type then facts := facts ++ (← Vjl.Contract.Eval.typedFacts d.toExpr d.type)
    let goal ← g.getType
    let some pf ← Vjl.Contract.Eval.typedProve facts goal 12
      | throwError "vjl_typed: cannot derive the typing of the arguments{indentExpr goal}"
    g.assign pf
  replaceMainGoal []

syntax (name := contractSemanticsWith) "vjl_contract_semantics_with " ident : tactic
syntax (name := contractSemantics) "vjl_contract_semantics" : tactic
syntax (name := contractValueDomain) "vjl_contract_value_domain" : tactic

open Lean Elab Tactic in
@[tactic contractSemanticsWith] def evalContractSemanticsWith : Tactic := fun stx => do
  let h : TSyntax `ident := ⟨stx[1]⟩
  Vjl.Contract.Eval.withFallback (← `(tactic| vjl_contract_simp_with $h))

open Lean Elab Tactic in
@[tactic contractSemantics] def evalContractSemantics : Tactic := fun _ => do
  Vjl.Contract.Eval.withFallback (← `(tactic| vjl_contract_simp_with Vjl.Contract.Outcome.or_positive))

open Lean Elab Tactic in
@[tactic contractValueDomain] def evalContractValueDomain : Tactic := fun _ => do
  Vjl.Contract.Eval.withFallback (← `(tactic| vjl_contract_value_domain_simp))
