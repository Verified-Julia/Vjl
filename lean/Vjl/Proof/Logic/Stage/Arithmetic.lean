/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean.Meta.Tactic.SplitIf
import Lean.Meta.Tactic.Rewrite
import Vjl.Proof.Bitwise
import Vjl.Proof.Logic.Stage.Lemmas
import Vjl.Proof.Logic.Stage.Bits

open Lean Meta Elab Tactic

namespace Vjl.Logic.Stage

theorem fmod_facts (x : Int) {p : Int} (hp : 0 < p) :
    0 ≤ x.fmod p ∧ x.fmod p < p ∧ x = p * x.fdiv p + x.fmod p := by
  rw [Int.fmod_eq_emod_of_nonneg x (Int.le_of_lt hp), Int.fdiv_eq_ediv_of_nonneg x (Int.le_of_lt hp)]
  exact ⟨Int.emod_nonneg x (Int.ne_of_gt hp), Int.emod_lt_of_pos x hp, (Int.mul_ediv_add_emod x p).symm⟩

theorem emod_facts (x : Int) {p : Int} (hp : 0 < p) : 0 ≤ x % p ∧ x % p < p ∧ x = p * (x / p) + x % p :=
  ⟨Int.emod_nonneg x (Int.ne_of_gt hp), Int.emod_lt_of_pos x hp, (Int.mul_ediv_add_emod x p).symm⟩

def goalLemmas : List Name :=
  [``inRange_i8, ``inRange_i16, ``inRange_i32, ``inRange_i64, ``inRange_i128, ``inRange_u8,
    ``inRange_u16, ``inRange_u32, ``inRange_u64, ``inRange_u128,
    ``BitOp.and_one, ``List.length_set, ``List.length_replicate, ``length_irange, ``List.length_take, ``List.length_drop, ``List.length_cons, ``List.length_nil, ``List.length_append, ``List.length_map, ``List.length_reverse, ``List.reverse_reverse,
    ``Measure.Lt, ``measure_lt_cons, ``measure_lt_nil, ``measure_lt_nil_right, ``Measure.maxLength,
    ``mem_irange, ``idx_set, ``ne_eq, ``not_exists, ``not_and, ``eq_self_iff_true, ``and_true, ``true_and, ``and_false, ``false_and, ``or_false, ``false_or,
    ``not_false_eq_true, ``not_true_eq_false, ``Bool.true_eq_false, ``Bool.false_eq_true, ``false_implies, ``true_implies, ``true_or, ``or_true, ``implies_true,
    ``Int.one_mul, ``Int.mul_one, ``Int.add_sub_cancel, ``Bool.decide_eq_true, ``eq_nil_iff_length, ``Int.zero_add, ``Int.add_zero, ``List.nil_append, ``List.append_nil, ``List.not_mem_nil,
    ``min_i8, ``max_i8, ``min_i16, ``max_i16, ``min_i32, ``max_i32, ``min_i64, ``max_i64, ``min_i128, ``max_i128, ``min_u8, ``max_u8, ``min_u16, ``max_u16, ``min_u32, ``max_u32, ``min_u64, ``max_u64, ``min_u128, ``max_u128,
    ``IntDict.ofFields_toFields, ``IntDict.length_ofFields, ``IntDict.has_put, ``IntDict.get_put, ``IntDict.length_put,
    ``IntDict.insertLimit_eq,
    ``bits_i8, ``bits_u8, ``bits_i16, ``bits_u16, ``bits_i32, ``bits_u32, ``bits_i64, ``bits_u64, ``bits_i128, ``bits_u128]

structure Closer where
  ctx : Simp.Context
  procs : Simp.SimprocsArray
  lemmas : Array Expr
  route : Bool := false
  owner : Name := .anonymous

def mkSimpCtx : MetaM Simp.Context := do
  let mut s : SimpTheorems := {}
  for n in goalLemmas do
    match (← getEnv).find? n with
    | some (.defnInfo _) => s ← s.addDeclToUnfold n
    | _ => s ← s.addConst n
  Simp.mkContext { failIfUnchanged := false } #[s] (← getSimpCongrTheorems)

def simpArithmetic (E : Closer) (g : MVarId) : MetaM (Option MVarId) := g.withContext do
  let maxExponent := exponentiation.threshold.get (← getOptions)
  let isBound (e : Expr) := e.isConstOf ``IntTy.min || e.isConstOf ``IntTy.max ||
    (e.isAppOfArity ``HPow.hPow 6 && (e.getArg! 0).isConstOf ``Int &&
      (e.getArg! 4).int?.isSome && (e.getArg! 5).nat?.any (· ≤ maxExponent))
  let mut limits := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      if (d.type.find? isBound).isSome then
        limits := limits.push d.fvarId
  if limits.isEmpty then return (← simpTarget g E.ctx E.procs).1
  let (result, _) ← simpGoal g E.ctx E.procs (fvarIdsToSimp := limits)
  return result.map Prod.snd

partial def splitIfs (g : MVarId) (budget : Nat) : MetaM (List MVarId) := do
  if budget == 0 then return [g]
  match ← splitIfTarget? g with
  | some (a, b) =>
    let l ← splitIfs a.mvarId (budget - 1)
    let r ← splitIfs b.mvarId (budget - 1)
    return l ++ r
  | none => return [g]

def idxCongr (g : MVarId) : MetaM MVarId := g.withContext do
  let isIdx := fun (x : Expr) => x.isAppOfArity ``idx 4 && !x.hasLooseBVars
  let gs := subterms (← instantiateMVars (← g.getType)) isIdx
  let mut ts := gs
  for d in ← getLCtx do
    unless d.isImplementationDetail do ts := subterms (← instantiateMVars d.type) isIdx ts
  let mut hs : Array Hypothesis := #[]
  let mut done : Array (Expr × Expr) := #[]
  for a in gs do
    for b in ts do
      if a == b || hs.size ≥ 12 || done.contains (b, a) then continue
      unless a.appFn!.appArg! == b.appFn!.appArg! && a.getAppFn == b.getAppFn do continue
      done := done.push (a, b)
      let eq ← mkEq a.appArg! b.appArg!
      let pf ← withLocalDeclD `h eq fun h => do mkLambdaFVars #[h] (← mkCongrArg a.appFn! h)
      hs := hs.push { userName := `idx_congr, type := ← inferType pf, value := pf }
  if hs.isEmpty then return g
  let (_, g) ← g.assertHypotheses hs
  return g

def substData (g : MVarId) : MetaM MVarId := do
  let mut g := g
  let mut progress := true
  while progress do
    progress := false
    let some d ← g.withContext do
        for d in ← getLCtx do
          if d.isImplementationDetail then continue
          let ty := (← instantiateMVars d.type).consumeMData
          unless ty.isAppOfArity ``Eq 3 do continue
          let α ← whnfR (ty.getArg! 0)
          if α.isConstOf ``Int || α.isConstOf ``Nat || α.isConstOf ``Bool then continue
          let a := ty.getArg! 1
          let b := ty.getArg! 2
          if (a.isFVar && !b.containsFVar a.fvarId!) || (b.isFVar && !a.containsFVar b.fvarId!) then
            return some d.fvarId
        return none
      | break
    let s ← saveState
    try
      g ← subst g d
      progress := true
    catch _ =>
      s.restore
  return g

def intTerms (g : MVarId) (p : Expr → Bool) : MetaM (Array Expr) := g.withContext do
  let mut ts := subterms (← instantiateMVars (← g.getType)) p
  for d in ← getLCtx do
    unless d.isImplementationDetail do ts := subterms (← instantiateMVars d.type) p ts
  return ts

def assertFacts (g : MVarId) (hs : Array Hypothesis) : MetaM MVarId := do
  if hs.isEmpty then return g
  let (_, g) ← g.assertHypotheses hs
  return g

def isIntOp (n : Name) (k : Nat) (e : Expr) : Bool :=
  e.isAppOfArity n k && !e.hasLooseBVars && (k != 6 || (e.getArg! 0).isConstOf ``Int)

def divFacts (g : MVarId) : MetaM MVarId := do
  let ts ← intTerms g fun e => e.isAppOfArity ``Int.fmod 2 || e.isAppOfArity ``Int.fdiv 2 ||
    e.isAppOfArity ``Int.tmod 2 || e.isAppOfArity ``Int.tdiv 2 || isIntOp ``HMod.hMod 6 e || isIntOp ``HDiv.hDiv 6 e
  let mut seen : Array (Nat × Expr × Expr) := #[]
  for e in ts do
    let n := e.getAppNumArgs
    let x := e.getArg! (n - 2)
    let b := e.getArg! (n - 1)
    let k := if e.isAppOf ``Int.fmod || e.isAppOf ``Int.fdiv then 0
      else if e.isAppOf ``Int.tmod || e.isAppOf ``Int.tdiv then 1 else 2
    unless seen.contains (k, x, b) do seen := seen.push (k, x, b)
  let mut hs : Array Hypothesis := #[]
  for (k, x, b) in seen do
    let some hb ← g.withContext (proveArith (← mkAppM ``LT.lt #[toExpr (0 : Int), b])) | continue
    let pf ← g.withContext do
      match k with
      | 0 => some <$> mkAppM ``fmod_facts #[x, hb]
      | 2 => some <$> mkAppM ``emod_facts #[x, hb]
      | _ => do
        let some hx ← proveArith (← mkAppM ``LE.le #[toExpr (0 : Int), x]) | return none
        some <$> mkAppM ``Vjl.tdiv_facts #[hx, hb]
    let some pf := pf | continue
    hs := hs.push { userName := `div_facts, type := ← g.withContext (inferType pf), value := pf }
  assertFacts g hs

partial def prodFacts (g : MVarId) : MetaM MVarId := do
  let ts := subterms (← instantiateMVars (← g.getType))
    fun e => isIntOp ``HMul.hMul 6 e && (e.getArg! 4).int?.isNone && (e.getArg! 5).int?.isNone
  if ts.isEmpty then return g
  let ts := ts.qsort fun a b => a.approxDepth < b.approxDepth
  let mut lits : Array Int := #[]
  for e in ← intTerms g fun e => e.int?.isSome do
    if let some v := e.int? then if v > 0 && !lits.contains v then lits := lits.push v
  let mut g := g
  for e in ts do
    let a := e.getArg! 4
    let b := e.getArg! 5
    let zero := toExpr (0 : Int)
    let some ha ← g.withContext (proveArith (← mkAppM ``LE.le #[zero, a])) | continue
    let some hb ← g.withContext (proveArith (← mkAppM ``LE.le #[zero, b])) | continue
    let mut hs : Array Hypothesis := #[]
    let pn ← g.withContext (mkAppM ``Vjl.prod_nonneg #[ha, hb])
    hs := hs.push { userName := `prod_facts, type := ← g.withContext (inferType pn), value := pn }
    let sorted := lits.qsort (· < ·)
    let upper (x : Expr) : MetaM (Option (Int × Expr)) := g.withContext do
      let tryC (c : Int) : MetaM (Option Expr) := do proveArith (← mkAppM ``LE.le #[x, toExpr c])
      let some top := sorted.back? | return none
      let some ht ← tryC top | return none
      let mut lo := 0
      let mut hi := sorted.size - 1
      let mut best := (top, ht)
      while lo < hi do
        let mid := (lo + hi) / 2
        match ← tryC sorted[mid]! with
        | some h => best := (sorted[mid]!, h); hi := mid
        | none => lo := mid + 1
      return some best
    if let (some (ca, hA), some (cb, hB)) := (← upper a, ← upper b) then
      let pl ← g.withContext (mkAppM ``Vjl.prod_le #[ha, hb, hA, hB])
      hs := hs.push { userName := `prod_facts, type := ← g.withContext (inferType pl), value := pl }
      unless lits.contains (ca * cb) do lits := lits.push (ca * cb)
    g ← assertFacts g hs
  return g

def appCongr (g : MVarId) : MetaM MVarId := g.withContext do
  let isApp := fun (x : Expr) => !x.hasLooseBVars && x.isApp && match x.getAppFn with
    | .const c _ => !skipHead.contains c && c != ``idx && !(`Vjl.Logic).isPrefixOf c
    | _ => false
  let gs := subterms (← instantiateMVars (← g.getType)) isApp
  let ts ← intTerms g isApp
  let mut hs : Array Hypothesis := #[]
  let mut done : Array (Expr × Expr) := #[]
  for a in gs do
    let ty ← whnfR (← inferType a)
    unless ty.isConstOf ``Int || ty.isConstOf ``Nat do continue
    for b in ts do
      if a == b || hs.size ≥ 12 || done.contains (b, a) then continue
      unless a.getAppFn == b.getAppFn && a.getAppNumArgs == b.getAppNumArgs do continue
      let xs := a.getAppArgs
      let ys := b.getAppArgs
      let mut diff : Array (Expr × Expr) := #[]
      let mut ok := true
      for (x, y) in xs.zip ys do
        if x == y then continue
        if (← whnfR (← inferType x)).isConstOf ``Int then diff := diff.push (x, y) else ok := false
      unless ok && !diff.isEmpty && diff.size ≤ 2 do continue
      done := done.push (a, b)
      let s ← saveState
      try
        let eqs ← diff.mapM fun (x, y) => mkEq x y
        let pf ← withLocalDeclsD (eqs.mapIdx fun k e => (Name.mkSimple s!"e{k}", fun _ => pure e)) fun hv => do
          let mut pf ← mkEqRefl a.getAppFn
          let mut k := 0
          for (x, y) in xs.zip ys do
            if x == y then pf ← mkCongrFun pf x
            else
              pf ← mkCongr pf hv[k]!
              k := k + 1
          mkLambdaFVars hv pf
        let ty ← inferType pf
        hs := hs.push { userName := `app_congr, type := ty, value := pf }
      catch _ => s.restore
  assertFacts g hs

def argsEq (cache : SideCache) (f : Expr) (ys xs : Array Expr) : MetaM (Option Expr) := do
  let mut pf ← mkEqRefl f
  let mut changed := false
  for (y, x) in ys.zip xs do
    if y == x then
      pf ← mkCongrFun pf x
      continue
    let ty ← whnfR (← inferType x)
    unless ty.isConstOf ``Int || ty.isConstOf ``Nat do return none
    let some h ← side cache (← mkEq y x) | return none
    pf ← mkCongr pf h
    changed := true
  return if changed then some pf else none

def congrHyp (g : MVarId) : MetaM Bool := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  let .const c _ := t.getAppFn | return false
  if skipHead.contains c then return false
  let xs := t.getAppArgs
  if xs.isEmpty then return false
  let cache : SideCache ← IO.mkRef {}
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := (← instantiateMVars d.type).consumeMData
    unless ty.getAppFn == t.getAppFn && ty.getAppNumArgs == xs.size do continue
    let s ← saveState
    let some eq ← argsEq cache t.getAppFn ty.getAppArgs xs | s.restore; continue
    g.assign (← mkEqMP eq d.toExpr)
    return true
  return false

partial def arithProp (p : Expr) : MetaM Bool := do
  let p := p.consumeMData
  if p.isConstOf ``False || p.isConstOf ``True then return true
  match p.getAppFn with
  | .const n _ =>
    if n == ``And || n == ``Or || n == ``Iff then
      return (← arithProp (p.getArg! 0)) && (← arithProp (p.getArg! 1))
    if n == ``Not then return ← arithProp p.appArg!
    if n == ``Eq || n == ``Ne || n == ``LE.le || n == ``LT.lt || n == ``GE.ge || n == ``GT.gt || n == ``Dvd.dvd then
      let t ← whnfR (p.getArg! 0)
      return t.isConstOf ``Int || t.isConstOf ``Nat
    return false
  | .forallE _ a b _ => return !b.hasLooseBVars && (← arithProp a) && (← arithProp b)
  | _ => return false

def arith (E : Closer) (g : MVarId) : MetaM Unit := do
  let t ← instantiateMVars (← g.getType)
  let g ← match obl? t with
    | some (_, _, p) => g.replaceTargetDefEq p
    | none => pure g
  let some g ← simpArithmetic E g | return
  let (_, g) ← g.intros
  let g ← simpHyps g
  let g' ← substData g
  let some g ← (if g' == g then pure (some g) else simpArithmetic E g') | return
  let s ← saveState
  try
    withReducible g.refl
    return
  catch _ => s.restore
  let g ← maskFacts (← rangeFacts g)
  for g in ← splitIfs g 4 do
    let ar ← g.withContext (arithProp (← instantiateMVars (← g.getType)))
    let (hs, cs) ← instFacts g
    let mut g ← assertAll g hs
    g ← idxCongr g
    let cheapClose (g : MVarId) : MetaM Bool := do
      let s ← saveState
      try
        withReducible g.assumption
        return true
      catch _ => s.restore
      if !ar then
        if ← (try congrHyp g catch _ => pure false) then return true
        s.restore
      return false
    let tryClose (g : MVarId) : MetaM Bool := do
      if ← cheapClose g then return true
      let s ← saveState
      try
        omegaLeaf g
        return true
      catch _ =>
        s.restore
        return false
    if !E.lemmas.isEmpty then
      if ← tryClose g then continue
    g ← useLemmas g E.lemmas
    if ← tryClose g then continue
    if ← wrapsIn g then
      if let some n ← bitNorm g (near := true) then
        g ← powFacts n
        if ← cheapClose g then continue
      g ← orFacts g
    unless ar do throwError "vjl: no arithmetic proof"
    g ← assertAll g cs
    unless cs.isEmpty do
      if ← tryClose g then continue
    g ← appCongr g
    g ← divFacts g
    g ← prodFacts g
    omegaLeaf g

def toNatRewrite (g : MVarId) : MetaM MVarId := g.withContext do
  let isToNat := fun (e : Expr) => e.isAppOfArity ``Int.toNat 1 && !e.hasLooseBVars
  let targets := subterms (← instantiateMVars (← g.getType)) isToNat
  let others ← intTerms g isToNat
  let mut g := g
  for x in targets do
    let cands ← (others.filter (· != x)).mapM fun y => mkAppM ``HAdd.hAdd #[y, mkNatLit 1]
    for rhs in #[mkNatLit 0] ++ cands do
      let some pf ← g.withContext (do proveArith (← mkEq x rhs)) | continue
      let r ← g.withContext (do g.rewrite (← g.getType) pf)
      g ← g.replaceTargetEq r.eNew r.eqProof
      break
  return g

def powCtx : MetaM Simp.Context := do
  let mut s : SimpTheorems := {}
  for n in [``Int.pow_succ, ``Int.pow_zero, ``Int.one_mul, ``Int.mul_one] do s ← s.addConst n
  Simp.mkContext {} #[s] (← getSimpCongrTheorems)

def litBound (lits : Array Int) (ok : Int → MetaM (Option Expr)) : MetaM (Option (Int × Expr)) := do
  if lits.isEmpty then return none
  let some h0 ← ok lits[lits.size - 1]! | return none
  let mut lo := 0
  let mut hi := lits.size - 1
  let mut best := (lits[lits.size - 1]!, h0)
  while lo < hi do
    let mid := (lo + hi) / 2
    match ← ok lits[mid]! with
    | some h => best := (lits[mid]!, h); hi := mid
    | none => lo := mid + 1
  return some best

def prodFactsAll (g : MVarId) : MetaM MVarId := do
  let ts ← intTerms g fun e => isIntOp ``HMul.hMul 6 e && (e.getArg! 4).int?.isNone && (e.getArg! 5).int?.isNone
  if ts.isEmpty then return g
  let mut lits : Array Int := #[]
  for e in ← intTerms g fun e => e.int?.isSome do
    if let some v := e.int? then if v > 0 && !lits.contains v then lits := lits.push v
  let up := lits.qsort (· < ·)
  let down := lits.qsort (· > ·)
  let zero := toExpr (0 : Int)
  let mut hs : Array Hypothesis := #[]
  for e in ts do
    let a := e.getArg! 4
    let b := e.getArg! 5
    let r ← g.withContext do
      let mut out : Array Expr := #[]
      let ha ← proveArith (← mkAppM ``LE.le #[zero, a])
      let hb ← proveArith (← mkAppM ``LE.le #[zero, b])
      let upper (x : Expr) := litBound up fun c => do proveArith (← mkAppM ``LE.le #[x, toExpr c])
      let lower (x : Expr) := litBound down fun c => do proveArith (← mkAppM ``LE.le #[toExpr c, x])
      if let (some ha, some hb) := (ha, hb) then
        out := out.push (← mkAppM ``Vjl.prod_nonneg #[ha, hb])
        if let (some (_, hA), some (_, hB)) := (← upper a, ← upper b) then
          out := out.push (← mkAppM ``Vjl.prod_le #[ha, hb, hA, hB])
      if let some hb := hb then
        if let some (_, hc) ← lower a then out := out.push (← mkAppM ``Vjl.prod_ge_left #[hc, hb])
      if let some ha := ha then
        if let some (_, hc) ← lower b then out := out.push (← mkAppM ``Vjl.prod_ge_right #[hc, ha])
      out.mapM fun pf => do return ({ userName := `prod_facts, type := ← inferType pf, value := pf } : Hypothesis)
    hs := hs ++ r
  assertFacts g hs

def nonlinear (E : Closer) (g : MVarId) : MetaM (Option MVarId) := do
  let t ← instantiateMVars (← g.getType)
  let g ← match obl? t with
    | some (_, _, p) => g.replaceTargetDefEq p
    | none => pure g
  let some g ← simpArithmetic E g | return none
  let (_, g) ← g.intros
  let g ← simpHyps g
  let g ← try substVars g catch _ => pure g
  let g ← rangeFacts g
  let g ← toNatRewrite g
  let (some g, _) ← simpTarget g (← powCtx) | return none
  let g ← prodFactsAll g
  let g ← divFacts g
  let g ← prodFactsAll g
  let s ← saveState
  try
    withReducible g.refl
    return none
  catch _ => s.restore
  try
    omegaLeaf g
    return none
  catch _ => s.restore
  return some g

end Vjl.Logic.Stage
