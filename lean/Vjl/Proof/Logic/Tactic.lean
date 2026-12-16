/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean.Elab.Command
import Lean.Elab.Tactic.Basic
import Lean.Meta.Tactic.Rename
import Lean.Meta.Tactic.Simp.Main
import Vjl.Proof.Bitwise
import Vjl.Proof.Logic.Seg

open Lean Meta Elab Tactic Command

namespace Vjl.Logic.VC

initialize registerTraceClass `vjl.vc

def folded : List Name := [``Vjl.Logic.Obl, ``Vjl.Logic.Seg, ``Vjl.Logic.Named, ``Vjl.Logic.Hyp, ``Vjl.Logic.Ret]

def coreUnfold : List Name :=
  [``OfNat.ofNat, ``HAdd.hAdd, ``HSub.hSub, ``Add.add, ``Sub.sub, ``Nat.add, ``Nat.sub, ``Nat.blt,
    ``Nat.beq, ``Nat.ble, ``and, ``or, ``not, ``Option.join, ``Option.map]

def isL2 (n : Name) : Bool := (`Vjl.Logic).isPrefixOf n && !folded.contains n

def isL2Type (ty : Expr) : Bool :=
  match ty.getForallBody.getAppFn with
  | .const n _ => (`Vjl.Logic).isPrefixOf n
  | _ => false

def unfoldPred (_ : Meta.Config) (info : ConstantInfo) : CoreM Bool := do
  let n := info.name
  if folded.contains n then return false
  if isL2 n || coreUnfold.contains n then return true
  if isInstanceCore (← getEnv) n then return true
  return isL2Type info.type

def whnfL (e : Expr) : MetaM Expr :=
  withCanUnfoldPred unfoldPred <| withTransparency .default <| whnf e

partial def evalStr (e : Expr) : MetaM (Option String) := do
  match e.consumeMData with
  | .lit (.strVal s) => return some s
  | e =>
    if e.isAppOfArity ``HAppend.hAppend 6 then
      let some a ← evalStr (e.getArg! 4) | return none
      let some b ← evalStr (e.getArg! 5) | return none
      return some (a ++ b)
    match e.getAppFn with
    | .const n _ =>
      if isL2 n then
        let e' ← whnfL e
        if e' == e then return none
        evalStr e'
      else return none
    | _ => return none

def natOps : List Name := [``HAdd.hAdd, ``HSub.hSub, ``HMul.hMul, ``Nat.add, ``Nat.sub, ``Nat.mul,
  ``Nat.succ, ``Nat.div, ``Nat.mod]

register_option vjl.vcFallbackBudget : Nat := {
  defValue := 20000
  descr := "heartbeats (in thousands) the obligation generator may spend in Lean's generic reduction of stuck terms"
}

structure RedState where
  cache : Std.HashMap Expr Expr := {}
  defs : Std.HashMap Name (Option (List Name × Expr × Nat)) := {}
  insts : Std.HashMap (Name × List Level) (Option (Expr × Nat)) := {}
  whnf : Std.HashMap Expr Expr := {}
  spent : Nat := 0

abbrev RedM := StateRefT RedState MetaM

def fallback (r : Name) (mj : Expr) : RedM Expr := do
  if let some v := (← get).whnf[mj]? then return v
  let budget := vjl.vcFallbackBudget.get (← getOptions) * 1000
  let c ← readThe Core.Context
  let now ← IO.getNumHeartbeats
  let outer := if c.maxHeartbeats == 0 then budget + 1 else c.maxHeartbeats - (now - c.initHeartbeats)
  let left := budget - min budget (← get).spent
  let start ← IO.getNumHeartbeats
  let stuck : MetaM Expr := throwError
    "vjl_vc: the obligation generator spent its budget (vjl.vcFallbackBudget) reducing {r} on a term headed by {mj.getAppFn}{indentExpr mj}"
  if left == 0 then return ← stuck
  let v ← (tryCatchRuntimeEx
    (withTheReader Core.Context (fun c => { c with maxHeartbeats := max 1 (min left outer) })
      (Core.withCurrHeartbeats (whnfD mj)))
    fun e => if e.isMaxHeartbeat && left ≤ outer then stuck else throw e : MetaM Expr)
  let stop ← IO.getNumHeartbeats
  modify fun s => { s with whnf := s.whnf.insert mj v, spent := s.spent + (stop - start) }
  return v

def natLit? (e : Expr) : Option Nat :=
  match e.consumeMData with
  | .lit (.natVal n) => some n
  | e => e.nat?

def mkBool (b : Bool) : Expr := mkConst (if b then ``Bool.true else ``Bool.false)

def foldNat (e : Expr) : MetaM (Option Expr) := do
  if e.hasFVar || e.hasMVar then return none
  let .const n _ := e.getAppFn | return none
  if (n == ``Nat.beq || n == ``Nat.ble || n == ``Nat.blt) && e.getAppNumArgs == 2 then
    let some a := natLit? (e.getArg! 0) | return none
    let some b := natLit? (e.getArg! 1) | return none
    return some (mkBool (if n == ``Nat.beq then a == b else if n == ``Nat.ble then a ≤ b else a < b))
  unless natOps.contains n do return none
  if (n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``HMul.hMul) && e.getAppNumArgs == 6 &&
      (e.getArg! 0).isConstOf ``Int then
    let some a := (e.getArg! 4).int? | return none
    let some b := (e.getArg! 5).int? | return none
    let v : Int := if n == ``HAdd.hAdd then a + b else if n == ``HSub.hSub then a - b else a * b
    return some (toExpr v)
  if (n == ``HAdd.hAdd || n == ``HSub.hSub || n == ``HMul.hMul) && !(e.getArg! 0).isConstOf ``Nat then
    return none
  if n == ``Nat.div || n == ``Nat.mod then
    let some a := natLit? (e.getArg! 0) | return none
    let some b := natLit? (e.getArg! 1) | return none
    return some (mkNatLit (if n == ``Nat.div then a / b else a % b))
  match ← (Meta.evalNat e).run with
  | some v => return some (mkNatLit v)
  | none => return none

partial def listLit? (e : Expr) : Option (Expr × Array Expr) :=
  go e #[]
where
  go (e : Expr) (acc : Array Expr) : Option (Expr × Array Expr) :=
    let e := e.consumeMData
    if e.isAppOfArity ``List.nil 1 then some (e.getArg! 0, acc)
    else if e.isAppOfArity ``List.cons 3 then go (e.getArg! 2) (acc.push (e.getArg! 1))
    else none

def mkListE (u : List Level) (ty : Expr) (xs : Array Expr) (tail? : Option Expr := none) : Expr :=
  xs.foldr (fun x acc => mkApp3 (.const ``List.cons u) ty x acc)
    (tail?.getD (mkApp (.const ``List.nil u) ty))

def fastList (e : Expr) : Option Expr := Id.run do
  let .const n us := e.getAppFn | return none
  let args := e.getAppArgs
  if n == ``Vjl.Logic.lookup && args.size == 3 then
    let some key := natLit? args[1]! | return none
    let some (_, bindings) := listLit? args[2]! | return none
    for binding in bindings do
      unless binding.isAppOfArity ``Prod.mk 4 do return none
      let some i := natLit? (binding.getArg! 2) | return none
      if i == key then
        return some (mkApp2 (.const ``Option.some us) args[0]! (binding.getArg! 3))
    return some (mkApp (.const ``Option.none us) args[0]!)
  if n == ``Vjl.Logic.drop && args.size == 3 then
    let some k := natLit? args[1]! | return none
    let mut l := args[2]!.consumeMData
    for _ in [0:k] do
      if l.isAppOfArity ``List.cons 3 then l := (l.getArg! 2).consumeMData
      else if l.isAppOfArity ``List.nil 1 then return some l
      else return none
    return some l
  if n == ``Vjl.Logic.getD && args.size == 4 then
    let some (_, xs) := listLit? args[1]! | return none
    let some i := natLit? args[2]! | return none
    return some (xs.getD i args[3]!)
  if n == ``Vjl.Logic.get? && args.size == 3 then
    let some (ty, xs) := listLit? args[1]! | return none
    let some i := natLit? args[2]! | return none
    return some (match xs[i]? with
      | some x => mkApp2 (.const ``Option.some us) ty x
      | none => mkApp (.const ``Option.none us) ty)
  if n == ``Vjl.Logic.len && args.size == 2 then
    let some (_, xs) := listLit? args[1]! | return none
    return some (mkNatLit xs.size)
  if n == ``Vjl.Logic.memN && args.size == 2 then
    let some k := natLit? args[0]! | return none
    let some (_, xs) := listLit? args[1]! | return none
    let mut found := false
    for x in xs do
      let some m := natLit? x | return none
      if m == k then found := true
    return some (mkBool found)
  if n == ``Vjl.Logic.map && args.size == 4 then
    let some (_, xs) := listLit? args[3]! | return none
    let .const _ [_, v] := e.getAppFn | return none
    return some (mkListE [v] args[1]! (xs.map fun x => mkApp args[2]! x))
  if n == ``Vjl.Logic.snoc && args.size == 3 then
    let some (ty, xs) := listLit? args[1]! | return none
    return some (mkListE us ty (xs.push args[2]!))
  if n == ``Vjl.Logic.setAt && args.size == 4 then
    let some (ty, xs) := listLit? args[1]! | return none
    let some i := natLit? args[2]! | return none
    return some (mkListE us ty (if i < xs.size then xs.set! i args[3]! else xs))
  return none

def defBody (n : Name) : RedM (Option (List Name × Expr × Nat)) := do
  if let some r := (← get).defs[n]? then return r
  let env ← getEnv
  let src := if env.contains (mkSmartUnfoldingNameFor n) then mkSmartUnfoldingNameFor n else n
  let r := match env.find? src with
    | some (.defnInfo d) => some (d.levelParams, d.value, d.value.getNumHeadLambdas)
    | _ => none
  modify fun s => { s with defs := s.defs.insert n r }
  return r

def instBody (n : Name) (us : List Level) : RedM (Option (Expr × Nat)) := do
  if let some r := (← get).insts[(n, us)]? then return r
  let r := match ← defBody n with
    | some (lps, body, ar) => some (body.instantiateLevelParams lps us, ar)
    | none => none
  modify fun s => { s with insts := s.insts.insert (n, us) r }
  return r

partial def litProp (e : Expr) : Bool :=
  let e := e.consumeMData
  let lit (x : Expr) : Bool := (natLit? x).isSome || x.int?.isSome
  if e.isAppOfArity ``Not 1 then litProp e.appArg!
  else if e.isAppOfArity ``LT.lt 4 || e.isAppOfArity ``LE.le 4 || e.isAppOfArity ``GT.gt 4 ||
      e.isAppOfArity ``GE.ge 4 then lit (e.getArg! 2) && lit (e.getArg! 3)
  else if e.isAppOfArity ``Eq 3 || e.isAppOfArity ``Ne 3 then lit (e.getArg! 1) && lit (e.getArg! 2)
  else false

def decideClosed? (p : Expr) : MetaM (Option Bool) := do
  if p.hasFVar || p.hasMVar || p.hasLooseBVars || !litProp p then return none
  try
    let r ← withTransparency .default <| whnf (← mkDecide p)
    return if r.isConstOf ``Bool.true then some true else if r.isConstOf ``Bool.false then some false else none
  catch _ => return none

def holdsByDecide (p : Expr) : MetaM (Option Expr) := do
  if p.hasFVar || p.hasMVar || p.hasLooseBVars then return none
  try
    let r ← withTransparency .default <| whnf (← mkDecide p)
    if r.isConstOf ``Bool.true then return some (← mkDecideProof p) else return none
  catch _ => return none

def applyDecided (lem : Expr) : MetaM (Option Expr) := do
  let mut lem := lem
  for _ in [0:4] do
    let .forallE _ p _ _ := (← inferType lem).consumeMData | break
    let some h ← holdsByDecide p | return none
    lem := mkApp lem h
  return some lem

def nonnegProof? (e : Expr) : MetaM (Option Expr) := do
  let e := e.consumeMData
  if e.isAppOfArity ``Nat.cast 3 && (e.getArg! 0).isConstOf ``Int then
    return some (mkApp (mkConst ``Int.natCast_nonneg) e.appArg!)
  if e.isAppOfArity ``Vjl.IntTy.wrap 2 then
    let x := (e.getArg! 1).consumeMData
    if x.isAppOfArity ``Vjl.BitOp.apply 4 && (x.getArg! 1).isConstOf ``Vjl.BitOp.and && (x.getArg! 3).int?.isSome then
      return ← applyDecided (mkApp3 (mkConst ``Vjl.BitOp.wrap_and_nonneg) (e.getArg! 0) (x.getArg! 2) (x.getArg! 3))
  if e.isAppOfArity ``HMod.hMod 6 && (e.getArg! 0).isConstOf ``Int && (e.getArg! 5).int?.isSome then
    return ← applyDecided (mkApp2 (mkConst ``Int.emod_nonneg) (e.getArg! 4) (e.getArg! 5))
  return none

def negNonneg? (p : Expr) : MetaM (Option Expr) := do
  let p := p.consumeMData
  unless p.isAppOfArity ``Not 1 do return none
  let q := p.appArg!.consumeMData
  unless q.isAppOfArity ``LE.le 4 && (q.getArg! 0).isConstOf ``Int && (q.getArg! 2).int? == some 0 do return none
  nonnegProof? (q.getArg! 3)

partial def hb (e : Expr) : Expr :=
  let f := e.getAppFn
  let f' := f.consumeMData
  if f'.isLambda && e.isApp then hb (f'.beta e.getAppArgs)
  else if f' == f then e else mkAppN f' e.getAppArgs

def natCtor (e : Expr) : Expr :=
  match natLit? e with
  | some 0 => mkConst ``Nat.zero
  | some (k + 1) => mkApp (mkConst ``Nat.succ) (mkRawNatLit k)
  | none => e

def ruleRhs (r : RecursorVal) (us : List Level) (c : Name) : RedM (Option (Expr × Nat)) := do
  let key := (r.name ++ c, us)
  if let some x := (← get).insts[key]? then return x
  let x := match r.rules.find? (·.ctor == c) with
    | some rule => some (rule.rhs.instantiateLevelParams r.levelParams us, rule.nfields)
    | none => none
  modify fun s => { s with insts := s.insts.insert key x }
  return x

def iota? (e : Expr) : RedM (Option Expr) := do
  let .const n us := e.getAppFn | return none
  let some (.recInfo r) := (← getEnv).find? n | return none
  let args := e.getAppArgs
  let majorIdx := r.getMajorIdx
  unless majorIdx < args.size do return none
  let major := natCtor args[majorIdx]!.consumeMData
  let .const c _ := major.getAppFn | return none
  let some (rhs, nfields) ← ruleRhs r us c | return none
  let margs := major.getAppArgs
  unless nfields ≤ margs.size do return none
  let rhs := mkAppN rhs (args.extract 0 (r.numParams + r.numMotives + r.numMinors))
  let rhs := mkAppN rhs (margs.extract (margs.size - nfields) margs.size)
  return some (hb (mkAppN rhs (args.extract (majorIdx + 1) args.size)))

def isCasesLike (env : Environment) (n : Name) : Bool :=
  match n with
  | .str _ s => s == "casesOn" || s.startsWith "_sparseCasesOn" || Meta.isMatcherCore env n
  | _ => false

def etaProd (e : Expr) : Expr :=
  if e.isAppOfArity ``Prod.mk 4 then
    let a := e.getArg! 2
    let b := e.getArg! 3
    if a.isAppOfArity ``Prod.fst 3 then
      let y := a.getArg! 2
      let isUnitTy (t : Expr) : Bool :=
        let t := t.consumeMData
        t.isConstOf ``Unit || t.isAppOfArity ``PUnit 0 ||
          (t.isAppOfArity ``Vjl.Logic.Ty.Ms 1 && (t.getArg! 0).isAppOfArity ``List.nil 1)
      let unitOk := isUnitTy (e.getArg! 1) && isUnitTy (a.getArg! 1) &&
        (b.isConstOf ``Unit.unit || b.isAppOfArity ``PUnit.unit 0 || (b.isConst && b.constName! == ``PUnit.unit))
      let bOk := (b.isAppOfArity ``Prod.snd 3 && b.getArg! 2 == y) || unitOk
      if bOk then y else e
    else e
  else e

mutual
partial def iotaR (e : Expr) : RedM (Option Expr) := do
  if let some r ← iota? e then return some r
  let .const n us := e.getAppFn | return none
  let some (.recInfo r) := (← getEnv).find? n | return none
  let args := e.getAppArgs
  unless r.getMajorIdx < args.size do return none
  let mj0 := args[r.getMajorIdx]!
  let mj ← red mj0
  if !(mj == mj0) then
    if let some x ← iota? (mkAppN e.getAppFn (args.set! r.getMajorIdx mj)) then return some x
  let coreHead := match mj.getAppFn with
    | .const c _ => !isL2 c
    | _ => false
  let mj' ← if coreHead then fallback n mj else pure mj
  if !(mj' == mj) then
    if let some x ← iota? (mkAppN e.getAppFn (args.set! r.getMajorIdx mj')) then
      return some x
  let env ← getEnv
  if r.numIndices == 0 && r.rules.length == 1 then
    let ind := r.getMajorInduct
    let some (.inductInfo iv) := env.find? ind | return none
    if !iv.isRec && iv.numIndices == 0 && !(← isProp (← inferType mj)) then
      let some rule := r.rules.head? | return none
      let params := args.extract 0 r.numParams
      let ctor := mkAppN (mkConst rule.ctor (us.drop (us.length - iv.levelParams.length))) params
      let ctor := (List.range rule.nfields).foldl (fun c i => mkApp c (Expr.proj ind i mj)) ctor
      return ← iota? (mkAppN e.getAppFn (args.set! r.getMajorIdx ctor))
  return none

partial def hnf (e : Expr) (top : Bool := true) : RedM (Option Expr) := do
  let e := hb e
  let .const n us := e.getAppFn | return some e
  let env ← getEnv
  if isRecCore env n then
    match ← iotaR e with
    | some e' => hnf e' false
    | none => return none
  else if isCasesLike env n then
    if !top && Meta.isMatcherCore env n then return some e
    let some (body, ar) ← instBody n us | return none
    let args := e.getAppArgs
    unless ar ≤ args.size do return none
    hnf (body.beta args) false
  else return some e

partial def red (e : Expr) : RedM Expr := do
  let e := e.headBeta.consumeMData
  if let some r := (← get).cache[e]? then return r
  let r ← go e
  modify fun s => { s with cache := s.cache.insert e r }
  return r

partial def go (e : Expr) : RedM Expr := do
  match e with
  | .forallE n ty body bi =>
    let (n, ty) ← binder n ty
    if !body.hasLooseBVars && ((← decideClosed? ty) == some false || (← negNonneg? ty).isSome) then
      return .forallE n ty body bi
    withLocalDecl n bi ty fun x => do
      let b ← red (body.instantiate1 x)
      mkForallFVars #[x] b
  | .lam n ty body bi =>
    let (n, ty) ← binder n ty
    withLocalDecl n bi ty fun x => do
      let b ← red (body.instantiate1 x)
      mkLambdaFVars #[x] b
  | .letE _ _ v b _ => red (b.instantiate1 v)
  | .proj s i x =>
    let x ← red x
    let e1 := Expr.proj s i x
    let e' ← whnfCore e1
    if e' != e1 then return ← red e'
    if (`Vjl.Logic).isPrefixOf s then
      let e' ← whnfL e1
      if e' != e1 then return ← red e'
    match (getStructureFields (← getEnv) s)[i]? with
    | some fld => mkProjection x fld
    | none => return e1
  | .const n _ =>
    if isL2 n then
      let e' ← whnfL e
      if e' != e then return ← red e'
    return e
  | .app .. =>
    if let some v ← foldNat e then return v
    let f := e.getAppFn
    let args := e.getAppArgs
    match f with
    | .const n us =>
      if let some info ← getMatcherInfo? n then
        let mut args := args
        for j in [0:info.numDiscrs] do
          let k := info.numParams + 1 + j
          if h : k < args.size then
            unless args[k].isLambda do args := args.set k (← red args[k])
        let e1 := mkAppN f args
        if let some e' ← hnf e1 then return ← red e'
        return e1
      if isRecCore (← getEnv) n then
        let args ← args.mapM fun a => if a.isLambda then pure a else red a
        let e1 := mkAppN f args
        if let some e' ← iotaR e1 then return ← red e'
        if n == ``Eq.rec && args.size ≥ 6 && args[1]! == args[4]! then
          return ← red (hb (mkAppN args[3]! (args.extract 6 args.size)))
        return e1
      if let some info ← getProjectionFnInfo? n then
        let args ← args.mapM fun a => if a.isLambda then pure a else red a
        let e1 := mkAppN f args
        if (`Vjl.Logic).isPrefixOf info.ctorName then
          let e' ← whnfCore e1
          if e' != e1 then return ← red e'
          let e' ← whnfL e1
          if e' != e1 then return ← red e'
          return e1
        if h : info.numParams < args.size then
          if (args[info.numParams]).isAppOf info.ctorName then
            if let some e2 ← unfoldDefinition? e1 then
              let e' ← whnfCore e2
              if e' != e1 then return ← red e'
        return e1
      if isL2 n then
        if let some (v, ar) ← instBody n us then
          if args.size ≥ ar then
            let args ← args.mapM fun a => if a.isLambda then pure a else red a
            let e1 := mkAppN f args
            if let some r := fastList e1 then return ← red r
            return ← red (v.beta args)
      let e1 := mkAppN f (← args.mapM red)
      if natOps.contains n || n == ``Nat.beq || n == ``Nat.ble || n == ``Nat.blt then
        if let some v ← foldNat e1 then return v
      return etaProd e1
    | _ => return mkAppN f (← args.mapM red)
  | _ => return e

partial def binder (n : Name) (ty : Expr) : RedM (Name × Expr) := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Vjl.Logic.Named 2 then
    let n' := match ← evalStr (ty.getArg! 0) with
      | some s => Name.mkSimple s
      | none => n
    return (n', ← red (ty.getArg! 1))
  return (n, ← red ty)
end

def kindName (k : Expr) : String :=
  match k.consumeMData.getAppFn with
  | .const (.str _ s) _ => s
  | _ => "goal"

structure SplitState where
  counts : Std.HashMap String Nat := {}
  olds : Std.HashMap String Nat := {}
  goals : Array MVarId := #[]

abbrev SplitM := StateRefT SplitState MetaM

def label (base : String) : SplitM String := do
  let s ← get
  let n := (s.counts.getD base 0) + 1
  set { s with counts := s.counts.insert base n }
  return if n == 1 then base else s!"{base}.{n}"

def labelOld (base : String) : SplitM String := do
  let s ← get
  let n := (s.olds.getD base 0) + 1
  set { s with olds := s.olds.insert base n }
  return if n == 1 then base else s!"{base}.{n}"

def clearUnused (g : MVarId) (xs : Array FVarId) : MetaM MVarId := do
  let mut g := g
  for x in xs.reverse do
    let t ← instantiateMVars (← g.getType)
    if t.containsFVar x then continue
    let lctx := (← g.getDecl).lctx
    let some d := lctx.find? x | continue
    if ← g.withContext (isProp d.type) then continue
    let used := lctx.any fun d => d.fvarId != x && d.type.containsFVar x
    if used then continue
    g ← g.tryClear x
  return g

def boolOf? (e : Expr) : Option (Expr × Expr) :=
  let e := e.consumeMData
  match e.getAppFn, e.getAppArgs with
  | .const ``Decidable.decide _, #[c, inst] =>
    let c := c.consumeMData
    match c.getAppFn, c.getAppArgs with
    | .const ``Eq _, #[t, b, v] => if t.isConstOf ``Bool && v.isConstOf ``Bool.true then some (b, inst) else none
    | _, _ => none
  | _, _ => none

def boolNorm (e : Expr) : Expr := ((boolOf? e).map (·.1)).getD e

partial def byHyp (p : Expr) : MetaM (Option Expr) := do
  let p := p.consumeMData
  if p.isAppOfArity ``Vjl.Logic.Hyp 2 then return ← byHyp (p.getArg! 1)
  if p.isAppOfArity ``And 2 then
    let some a ← byHyp (p.getArg! 0) | return none
    let some b ← byHyp (p.getArg! 1) | return none
    return some (mkApp4 (mkConst ``And.intro) (p.getArg! 0) (p.getArg! 1) a b)
  if (← decideClosed? p) == some true then return some (← mkDecideProof p)
  if p.isAppOfArity ``Eq 3 then
    let lhs := p.getArg! 1
    let rhs := p.getArg! 2
    if lhs == rhs then return some (← mkEqRefl lhs)
    if ← withReducible (isDefEq lhs rhs) then return some (← mkEqRefl lhs)
    if lhs.isAppOfArity ``Decidable.decide 2 then
      let condition := lhs.getArg! 0
      if condition.isAppOfArity ``Eq 3 && condition.getArg! 1 == rhs && (condition.getArg! 2).isConstOf ``Bool.true then
        return some (mkApp2 (mkConst ``Bool.decide_eq_true) rhs lhs.appArg!)
  let flipped := if p.isAppOfArity ``Ne 3 then some (mkApp3 p.getAppFn (p.getArg! 0) (p.getArg! 2) (p.getArg! 1))
    else none
  for d in ← getLCtx do
    if d.isImplementationDetail then continue
    let ty := d.type.consumeMData
    if ty == p then return some d.toExpr
    if let some q := flipped then
      if ty == q then
        return some (mkApp4 (mkConst ``Ne.symm p.getAppFn.constLevels!) (p.getArg! 0) (p.getArg! 2) (p.getArg! 1) d.toExpr)
  let some d := p.find? fun e => !e.hasLooseBVars && (boolOf? e).isSome | return none
  let some (b, inst) := boolOf? d | return none
  let some h ← byHyp (p.replace fun e => if e == d then some b else none) | return none
  let motive ← withLocalDeclD `b (mkConst ``Bool) fun z => do
    mkLambdaFVars #[z] (p.replace fun e => if e == d then some z else none)
  return some (← mkEqMPR (← mkCongrArg motive (mkApp2 (mkConst ``Bool.decide_eq_true) b inst)) h)

def caseLabel (label : String) : String := (label.splitOn "@L").head!

def linePart (label : String) : String :=
  match label.splitOn "@L" with
  | _ :: rest@(_ :: _) => "@L" ++ "@L".intercalate rest
  | _ => ""

def accessible (n : Name) : Bool := !n.isAnonymous && !n.hasMacroScopes && !n.isInternal

def nameStr (n : Name) : String := n.toString (escape := false)

def subscript (k : Nat) : String := (toString k).map fun c => Char.ofNat (c.toNat - '0'.toNat + 0x2080)

def factSuffixes : List String := ["_range", "_len", "_elems"]

def freshSuffix (lctx : LocalContext) (base : String) : String := Id.run do
  for k in [1:lctx.decls.size + 2] do
    unless (lctx.findFromUserName? (Name.mkSimple s!"{base}_{k}")).isSome do return s!"{base}_{k}"
  return base ++ "_0"

def ordinals (g : MVarId) : MetaM (Std.HashMap FVarId Nat) := do
  let mut count : Std.HashMap Name Nat := {}
  let mut ord : Std.HashMap FVarId Nat := {}
  for d in (← g.getDecl).lctx do
    if d.isImplementationDetail then continue
    let k := count.getD d.userName 0 + 1
    count := count.insert d.userName k
    ord := ord.insert d.fvarId k
  return ord

def settleNames (g : MVarId) (ord : Std.HashMap FVarId Nat) : MetaM MVarId := do
  let lctx := (← g.getDecl).lctx
  let mut last : Std.HashMap Name FVarId := {}
  let mut taken : Std.HashSet Name := {}
  for d in lctx do
    unless d.isImplementationDetail do
      last := last.insert d.userName d.fvarId
      taken := taken.insert d.userName
  let mut g := g
  let mut fresh : Array (FVarId × String) := #[]
  for d in lctx do
    if d.isImplementationDetail || !accessible d.userName then continue
    if last[d.userName]? == some d.fvarId then continue
    let base := nameStr d.userName
    let mut owner := none
    for (v, nv) in fresh do
      let vn := nameStr (lctx.get! v).userName
      for suf in factSuffixes do
        if base == vn ++ suf && d.type.containsFVar v then owner := some (nv ++ suf)
    let mut k := ord.getD d.fvarId 1
    let mut cand := owner.getD s!"{base}_{k}"
    while taken.contains (Name.mkSimple cand) do
      k := k + 1
      cand := s!"{base}_{k}"
    g ← g.rename d.fvarId (Name.mkSimple cand)
    taken := taken.insert (Name.mkSimple cand)
    fresh := fresh.push (d.fvarId, cand)
  return g

def hypName (g : MVarId) (m : String) : MetaM Name := g.withContext do
  let lctx ← getLCtx
  let some d := lctx.findFromUserName? (Name.mkSimple m) | return Name.mkSimple m
  if d.isImplementationDetail || (← isProp d.type) then return Name.mkSimple m
  return Name.mkSimple (freshSuffix lctx m)

def fvarStr? (e : Expr) : MetaM (Option String) := do
  let .fvar f := e.consumeMData | return none
  let n := (← f.getDecl).userName
  return if accessible n then some (nameStr n) else none

partial def lengthArg? (e : Expr) : Option Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``List.length 2 then some (e.getArg! 1)
  else if e.isAppOfArity ``Nat.cast 3 || e.isAppOfArity ``NatCast.natCast 3 || e.isAppOfArity ``Int.ofNat 1 then
    lengthArg? e.appArg!
  else none

def factName? (ty : Expr) : MetaM (Option Name) := do
  let ty := ty.consumeMData
  if ty.isAppOfArity ``Vjl.IntTy.InRange 2 then
    let x := ty.getArg! 1
    if let some n ← fvarStr? x then return some (Name.mkSimple (n ++ "_range"))
    if let some v := lengthArg? x then
      if let some n ← fvarStr? v then return some (Name.mkSimple (n ++ "_len"))
    return none
  if let .forallE _ _ (.forallE _ dom _ _) _ := ty then
    let dom := dom.consumeMData
    if dom.isAppOfArity ``Membership.mem 5 then
      if let some n ← fvarStr? (dom.getArg! 3) then return some (Name.mkSimple (n ++ "_elems"))
  return none

def caseTag (new old : String) : Name :=
  if new == old then Name.mkSimple new else Name.str (Name.mkSimple new) old

def dualTag? : Name → Option (String × String)
  | .str (.str .anonymous new) old => if new.contains '.' && old.contains '.' then some (new, old) else none
  | _ => none

def tagNames (n : Name) : List String :=
  match dualTag? n with
  | some (new, old) => [new, old]
  | none => [nameStr n]

def newName (n : Name) : String := (tagNames n).head!

def extendTag (n : Name) (suffix : String) : Name :=
  match dualTag? n with
  | some (new, old) => Name.str (Name.mkSimple (new ++ suffix)) (old ++ suffix)
  | none => Name.mkSimple (nameStr n ++ suffix)

def opNames : List (Name × String) :=
  [(``HAdd.hAdd, "add"), (``HSub.hSub, "sub"), (``HMul.hMul, "mul"), (``Neg.neg, "neg"),
    (``Int.tdiv, "div"), (``Int.fdiv, "fld"), (``Int.tmod, "rem"), (``Int.fmod, "mod"),
    (``HDiv.hDiv, "div"), (``HMod.hMod, "mod"), (``HPow.hPow, "pow"), (``Min.min, "min"),
    (``Max.max, "max"), (``ite, "abs"), (``HShiftLeft.hShiftLeft, "shl"),
    (``HShiftRight.hShiftRight, "shr")]

def opOf? (e : Expr) : Option String :=
  match e.consumeMData.getAppFn with
  | .const n _ => (opNames.find? (·.1 == n)).map (·.2)
  | _ => none

def varsOf (e : Expr) : MetaM (Array String) := do
  let lctx ← getLCtx
  let mut out := #[]
  for f in (collectFVars {} e).fvarIds do
    let some d := lctx.find? f | continue
    if d.isImplementationDetail || !accessible d.userName then continue
    let s := nameStr d.userName
    unless out.contains s do out := out.push s
  return out

def varList (vs : Array String) : String := ",".intercalate (vs.toList.take 3)

partial def literalsOf (e : Expr) (acc : Array String := #[]) : Array String :=
  let e := e.consumeMData
  if acc.size ≥ 3 then acc
  else match e.int?, e.nat? with
    | some k, _ => acc.push (toString k)
    | _, some k => acc.push (toString k)
    | _, _ => if e.isApp then e.getAppArgs.foldl (fun a x => literalsOf x a) acc else acc

def argsOf (e : Expr) : MetaM String := do
  let vs ← varsOf e
  return varList (if vs.isEmpty then literalsOf e else vs)

partial def components (e : Expr) : List Expr :=
  let e := e.consumeMData
  if e.isAppOfArity ``Prod.mk 4 then e.getArg! 2 :: components (e.getArg! 3) else [e]

def unitValue (e : Expr) : Bool :=
  let e := e.consumeMData
  e.isConstOf ``Unit.unit || e.isAppOfArity ``PUnit.unit 0

def literalStr? (e : Expr) : Option String :=
  let e := e.consumeMData
  match e.int? with
  | some k => some (toString k)
  | none =>
    match e.nat? with
    | some k => some (toString k)
    | none =>
      if e.isConstOf ``Bool.true then some "true"
      else if e.isConstOf ``Bool.false then some "false"
      else none

def partStr (e : Expr) : MetaM String := do
  if let some n ← fvarStr? e then return n
  if let some l := literalStr? e then return l
  return "_"

def postSite (r : Expr) : MetaM String := do
  let parts := (components r).filter (!unitValue ·)
  match parts with
  | [] => return "()"
  | [e] =>
    if let some n ← fvarStr? e then return s!"({n})"
    if let some l := literalStr? e then return s!"({l})"
    return (opOf? e).getD "" ++ s!"({← argsOf e})"
  | es => return s!"({",".intercalate (← (es.take 8).mapM partStr)})"

def boundsSite? (p : Expr) : MetaM (Option String) := do
  let some len := p.find? fun e => e.isAppOfArity ``List.length 2 | return none
  let some a := (← varsOf (len.getArg! 1))[0]? | return none
  let p := p.consumeMData
  if p.isAppOfArity ``And 2 && (p.getArg! 0).consumeMData.isAppOfArity ``LE.le 4 then
    return some s!"{a}[{← argsOf ((p.getArg! 0).consumeMData.getArg! 3)}]"
  return some s!"{a}[{varList ((← varsOf p).filter (· != a))}]"

def siteOf (kind : String) (p : Expr) (ret? : Option Expr) : MetaM String := do
  if kind == "post" then
    if let some r := ret? then return ← postSite r
  if kind == "bounds" then
    if let some s ← boundsSite? p then return s
  if let some q := p.find? fun e => e.isAppOfArity ``Vjl.IntTy.InRange 2 then
    let e := q.getArg! 1
    if kind == "overflow" then return (opOf? e).getD "" ++ s!"({← argsOf e})"
    if kind == "convert" then return kindName (q.getArg! 0) ++ s!"({← argsOf e})"
    if kind == "div" then return s!"({← argsOf e})"
  return s!"({← argsOf p})"

def siteName (base site : String) : String :=
  if site.startsWith "(" then base ++ site else base ++ "." ++ site

def classical (x : Expr) : Bool :=
  x.isAppOfArity ``Decidable.decide 2 && (x.getArg! 1).isAppOfArity ``Classical.propDecidable 1

def normDecide (e : Expr) : MetaM (Option (Expr × Expr)) := do
  if (e.find? classical).isNone then return none
  let thms ← ({} : SimpTheorems).addConst ``decide_eq_true_eq
  let thms ← thms.addConst ``decide_eq_false_iff_not
  let ctx ← Simp.mkContext {} #[thms] (← getSimpCongrTheorems)
  let (r, _) ← simp e ctx
  let mut cur := r.expr
  let mut pf ← r.getProof
  let mut seen : Array Expr := #[]
  for _ in [0:64] do
    let some o := cur.find? fun x => classical x && !x.hasLooseBVars && !seen.contains x | break
    seen := seen.push o
    let p := o.getArg! 0
    let inst? ← try synthInstance? (mkApp (mkConst ``Decidable) p) catch _ => pure none
    let some inst := inst? | continue
    if inst.isAppOfArity ``Classical.propDecidable 1 then continue
    let heq ← mkCongrArg (mkApp (mkConst ``Decidable.decide) p) (← mkAppM ``Subsingleton.elim #[o.getArg! 1, inst])
    let m ← kabstract cur o
    pf ← mkEqTrans pf (← mkCongrArg (.lam `x (mkConst ``Bool) m .default) heq)
    cur := m.instantiate1 (mkApp2 (mkConst ``Decidable.decide) p inst)
  if cur == e then return none
  return some (cur, pf)

def normDomain (g : MVarId) : MetaM MVarId := g.withContext do
  let .forallE n ty body bi := (← instantiateMVars (← g.getType)).consumeMData | return g
  if body.hasLooseBVars then return g
  let some (ty', pf) ← normDecide ty | return g
  let g' ← mkFreshExprSyntheticOpaqueMVar (.forallE n ty' body bi) (← g.getTag)
  g.assign (.lam n ty (mkApp g' (mkApp4 (mkConst ``Eq.mp [.zero]) ty ty' pf (.bvar 0))) bi)
  return g'.mvarId!

def ghostEx? (ty : Expr) : MetaM (Option Expr) := do
  let ty := ty.consumeMData
  unless ty.isAppOfArity ``Vjl.Logic.Hyp 2 do return none
  let q := (ty.getArg! 1).consumeMData
  unless q.isAppOfArity ``Vjl.Logic.Hyp 2 do return none
  unless (← evalStr (q.getArg! 0)) == some "ghost" do return none
  let ex := (q.getArg! 1).consumeMData
  unless ex.isAppOfArity ``Exists 2 && (ex.getArg! 1).consumeMData.isLambda do return none
  return some ex

partial def andParts (p h : Expr) : Array (Expr × Expr) :=
  let p := p.consumeMData
  if p.isAppOfArity ``And 2 then
    let a := p.getArg! 0
    let b := p.getArg! 1
    andParts a (mkApp3 (mkConst ``And.left) a b h) ++ andParts b (mkApp3 (mkConst ``And.right) a b h)
  else if p.isConstOf ``True then #[]
  else #[(p, h)]

partial def split (g : MVarId) (seg : String) (xs : Array FVarId) (pfx : String := "") : SplitM Unit := g.withContext do
  let t := (← instantiateMVars (← g.getType)).consumeMData
  if t.isAppOfArity ``Vjl.Logic.Seg 2 then
    let some l ← evalStr (t.getArg! 0) | throwError "vjl_vc: unnamed segment"
    let g ← g.replaceTargetDefEq (t.getArg! 1)
    split g (pfx ++ l) xs pfx
  else if t.isAppOfArity ``And 2 then
    let a := t.getArg! 0
    let b := t.getArg! 1
    let ga ← mkFreshExprSyntheticOpaqueMVar a
    let gb ← mkFreshExprSyntheticOpaqueMVar b
    g.assign (mkApp4 (mkConst ``And.intro) a b ga gb)
    split ga.mvarId! seg xs pfx
    split gb.mvarId! seg xs pfx
  else if t.isConstOf ``True then
    g.assign (mkConst ``True.intro)
  else if t.isAppOfArity ``Vjl.Logic.Obl 3 then
    let k := t.getArg! 0
    let body := (t.getArg! 2).consumeMData
    let (ret?, g, t) ← if body.isAppOfArity ``Vjl.Logic.Ret 3 then do
        let t' := mkApp3 (mkConst ``Vjl.Logic.Obl) k (t.getArg! 1) (body.getArg! 2)
        pure (some (body.getArg! 1), ← g.replaceTargetDefEq t', t')
      else pure (none, g, t)
    let (g, p) ← match ← normDecide (t.getArg! 2) with
      | some (p, pf) => do
        let g ← g.replaceTargetEq (mkApp3 (mkConst ``Vjl.Logic.Obl) k (t.getArg! 1) p)
          (← mkCongrArg (mkApp2 (mkConst ``Vjl.Logic.Obl) k (t.getArg! 1)) pf)
        pure (g, p)
      | none => pure (g, t.getArg! 2)
    if p.consumeMData.isConstOf ``True then
      g.assign (mkConst ``True.intro)
      return
    if let some pf ← byHyp p then
      g.assign pf
      return
    let given := (← evalStr (t.getArg! 1)).getD ""
    let named := caseLabel given
    let line := linePart given
    let kind := kindName k
    let base := seg ++ "." ++ kind
    let old ← labelOld (if named.isEmpty then base else base ++ "." ++ named)
    let new ← if named.isEmpty then do label (siteName base (← siteOf kind p ret?))
      else label (base ++ "." ++ named)
    let g ← g.replaceTargetDefEq (mkApp3 (mkConst ``Vjl.Logic.Obl) k (mkStrLit (new ++ line)) p)
    let ord ← ordinals g
    let g ← clearUnused g xs
    let g ← settleNames g ord
    g.setTag (caseTag new old)
    modify fun s => { s with goals := s.goals.push g }
  else if let .forallE n ty body bi := t then
    if body.hasLooseBVars || !(← isProp ty) then
      let (x, g) ← g.intro1P
      split g seg (xs.push x) pfx
    else
      let ty := ty.consumeMData
      let closed ← decideClosed? ty
      let dead ← negNonneg? ty
      let ghost ← ghostEx? ty
      if closed == some true then
        let g' ← mkFreshExprSyntheticOpaqueMVar body
        g.assign (.lam n ty g' bi)
        split g'.mvarId! seg xs pfx
      else if closed == some false then
        g.assign (.lam n ty (mkApp4 (mkConst ``absurd [.zero]) ty body (.bvar 0)
          (← mkDecideProof (mkNot ty))) bi)
      else if let some pf := dead then
        g.assign (.lam n ty (mkApp2 (mkConst ``False.elim [.zero]) body (mkApp (.bvar 0) pf)) bi)
      else if ty.isConstOf ``True then
        let g' ← mkFreshExprSyntheticOpaqueMVar body
        g.assign (.lam n ty g' bi)
        split g'.mvarId! seg xs pfx
      else if let some ex := ghost then
        let α := ex.getArg! 0
        let .lam xn _ pb _ := (ex.getArg! 1).consumeMData | throwError "vjl_vc: unexpected existential"
        let g' ← mkFreshExprSyntheticOpaqueMVar
          (.forallE xn α (.forallE n (mkApp2 (mkConst ``Vjl.Logic.Hyp) (ty.getArg! 0) pb) body bi) .default)
        g.assign (.lam n ty (mkAppN (mkConst ``Exists.elim [← getLevel α]) #[α, ex.getArg! 1, body, .bvar 0, g']) bi)
        split g'.mvarId! seg xs pfx
      else if ty.isAppOfArity ``Vjl.Logic.Hyp 2 then
        let name := (← evalStr (ty.getArg! 0)).getD "hyp"
        let parts ← (andParts (ty.getArg! 1) (.bvar 0)).mapM fun (q, pf) => do
          let q := q.consumeMData
          if q.isAppOfArity ``Vjl.Logic.Hyp 2 then
            return ((← evalStr (q.getArg! 0)).getD name, (q.getArg! 1).consumeMData, pf)
          return (name, q, pf)
        let names := parts.mapIdx fun i (m, _, _) =>
          if (parts.filter (·.1 == m)).size == 1 then m
          else m ++ subscript (((parts.extract 0 i).filter (·.1 == m)).size + 1)
        let parts := parts.map fun (_, q, pf) => (q, pf)
        let tgt := (parts.zip names).foldr (fun ((q, _), m) acc => .forallE (Name.mkSimple m) q acc .default) body
        let g' ← mkFreshExprSyntheticOpaqueMVar tgt
        g.assign (.lam n ty (mkAppN g' (parts.map (·.2))) bi)
        let mut g := g'.mvarId!
        let mut xs := xs
        for m in names do
          g ← normDomain g
          let m ← hypName g m
          let (x, g') ← g.intro m
          xs := xs.push x
          g := g'
        split g seg xs pfx
      else if ty.isAppOfArity ``And 2 then
        let a := ty.getArg! 0
        let b := ty.getArg! 1
        let g' ← mkFreshExprSyntheticOpaqueMVar (mkForall n bi a (mkForall n bi b body))
        g.assign (.lam n ty (mkApp2 g' (mkApp3 (mkConst ``And.left) a b (.bvar 0))
          (mkApp3 (mkConst ``And.right) a b (.bvar 0))) bi)
        split g'.mvarId! seg xs pfx
      else
        let g' ← normDomain g
        if g' != g then return ← split g' seg xs pfx
        match ← factName? ty with
        | some m =>
          let (x, g) ← g.intro m
          split g seg (xs.push x) pfx
        | none =>
          let (x, g) ← g.intro1
          split g seg (xs.push x) pfx
  else
    let l ← label (seg ++ ".goal")
    let g ← settleNames g (← ordinals g)
    g.setTag (Name.mkSimple l)
    modify fun s => { s with goals := s.goals.push g }

def fnPrefix (t : Expr) : MetaM String := do
  let t := t.consumeMData
  unless t.isAppOfArity ``Vjl.Logic.SVC 3 || t.isAppOfArity ``Vjl.Logic.SVC.part 4 do return ""
  let o ← whnfD (mkApp2 (mkConst ``Vjl.Logic.specOf) (t.getArg! 1) (t.getArg! 2))
  unless o.isAppOfArity ``Option.some 2 do return ""
  match ← evalStr (mkApp (mkConst ``Vjl.Logic.TSpec.name) o.appArg!) with
  | some n => return n ++ "."
  | none => return ""

def vc (g : MVarId) : MetaM (List MVarId) := g.withContext do
  let t ← instantiateMVars (← g.getType)
  let t ← match t.consumeMData with
    | .const (.str _ "Obligations") _ => pure ((← unfoldDefinition? t).getD t)
    | _ => pure t
  let pfx ← fnPrefix t
  let (t', _) ← (red t).run {}
  trace[vjl.vc] "{t'}"
  let g ← g.replaceTargetDefEq t'
  let (_, s) ← (split g "vc" #[] pfx).run {}
  return s.goals.toList

elab "vjl_vc" : tactic => do
  let gs ← vc (← getMainGoal)
  replaceMainGoal gs

syntax (name := vjlAt) "vjl_at " str " => " tacticSeq : tactic

@[tactic vjlAt] def evalAt : Tactic := fun stx => do
  let some pfx := stx[1].isStrLit? | throwUnsupportedSyntax
  let mut out : Array MVarId := #[]
  let mut hit := false
  for g in ← getGoals do
    if ← g.isAssigned then continue
    if (tagNames (← g.getTag)).any (·.startsWith pfx) then
      hit := true
      setGoals [g]
      evalTactic stx[3]
      out := out ++ (← getUnsolvedGoals)
    else out := out.push g
  unless hit do throwError "vjl_at: no goal is named {pfx}…"
  setGoals out.toList

def findCase? (gs : List MVarId) (tag : Name) : MetaM (Option MVarId) := do
  let name (g : MVarId) : MetaM Name := return (← g.getDecl).userName.eraseMacroScopes
  if let some g ← gs.findM? fun g => return tag == (← name g) then return some g
  if let some g ← gs.findM? fun g => return tag.isSuffixOf (← name g) then return some g
  gs.findM? fun g => return tag.isPrefixOf (← name g)

initialize closedGoals : EnvExtension (Array (Name × Name)) ← registerEnvExtension (pure #[]) (asyncMode := .local)

def noteClosed (owner : Name) (tags : Array Name) : CoreM Unit := do
  unless tags.isEmpty do modifyEnv (closedGoals.modifyState · (· ++ tags.map (owner, ·)))

def closedBy (owner n : Name) (tags : Array (Name × Name)) : Bool :=
  tags.any fun (o, t) => o == owner && (n == t || n.isSuffixOf t || n.isPrefixOf t)

def proofOwner : TacticM Name := do
  return ((← Term.getDeclName?).getD `vjl) ++ `vjl

@[tactic Lean.Parser.Tactic.case] def skipClosedCase : Tactic := fun stx => do
  let closed := closedGoals.getState (← getEnv)
  if closed.isEmpty then throwUnsupportedSyntax
  let args := stx[1].getSepArgs
  unless args.size == 1 do throwUnsupportedSyntax
  let tag := args[0]![0][0]
  unless tag.isIdent && args[0]![1].getNumArgs == 0 do throwUnsupportedSyntax
  let n := tag.getId.eraseMacroScopes
  if (← findCase? (← getUnsolvedGoals) n).isSome || !closedBy (← proofOwner) n closed then throwUnsupportedSyntax
  logWarningAt tag m!"vjl: the automation closed {n}; remove this case"

@[tactic Lean.Parser.Tactic.case] def recordCase : Tactic := fun stx => do
  let some path ← IO.getEnv "VJL_CASE_MAP" | throwUnsupportedSyntax
  let mut gs ← getUnsolvedGoals
  for arg in stx[1].getSepArgs do
    let tag := arg[0][0]
    unless tag.isIdent do continue
    let n := tag.getId.eraseMacroScopes
    let some g ← findCase? gs n | continue
    gs := gs.erase g
    if let some (new, old) := dualTag? (← g.getTag) then
      if nameStr n == old then
        IO.FS.withFile path .append fun h => h.putStrLn s!"{old}\t{new}"
  throwUnsupportedSyntax

elab "#vjl_vc " e:term : command => liftTermElabM do
  let p ← Term.elabTerm e (some (mkSort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let p ← instantiateMVars p
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let gs ← vc g.mvarId!
  if gs.isEmpty then logInfo "no goals"
  else logInfo (MessageData.joinSep (← gs.mapM fun g => do
    return MessageData.ofGoal g) "\n")

def forbidden (n : Name) : Bool :=
  [``Vjl.Value, ``Vjl.Heap, ``Vjl.Env, ``Vjl.IsVec, ``Vjl.IsVecVec, ``Vjl.Frame, ``Vjl.wp, ``Vjl.Prim,
    ``Vjl.Program, ``Vjl.Logic.SVal, ``Vjl.Logic.St, ``Vjl.Logic.Out, ``Vjl.Logic.seg].any (·.isPrefixOf n) ||
  ((`Vjl.Logic).isPrefixOf n && n != ``Vjl.Logic.Obl && !(``Vjl.Logic.Kind).isPrefixOf n)

elab "#vjl_vc_clean " e:term : command => liftTermElabM do
  let p ← Term.elabTerm e (some (mkSort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let p ← instantiateMVars p
  let g ← mkFreshExprSyntheticOpaqueMVar p
  let gs ← vc g.mvarId!
  let mut bad : Array Name := #[]
  for g in gs do
    let mut es := #[← instantiateMVars (← g.getType)]
    for d in (← g.getDecl).lctx do
      unless d.isImplementationDetail do es := es.push (← instantiateMVars d.type)
    for e in es do
      for c in e.getUsedConstants do
        if forbidden c && !bad.contains c then bad := bad.push c
  if bad.isEmpty then logInfo m!"clean: {gs.length} goals"
  else logInfo m!"forbidden constants: {bad}"

def timed (e : Syntax) : TermElabM (Nat × Nat × Nat × Nat × Nat) := do
  let p ← Term.elabTerm e (some (mkSort .zero))
  Term.synthesizeSyntheticMVarsNoPostponing
  let p ← instantiateMVars p
  let t0 ← IO.monoNanosNow
  let (p', _) ← (red p).run {}
  let t1 ← IO.monoNanosNow
  let (_, s) ← ((do
      let g ← mkFreshExprSyntheticOpaqueMVar p'
      split g.mvarId! "vc" #[]) : SplitM Unit).run {}
  let t2 ← IO.monoNanosNow
  let name ← mkFreshUserName `vjl_vc_kernel
  let ty ← mkArrow p' p
  let decl := Declaration.thmDecl
    { name := name, levelParams := [], type := ty, value := .lam `h p' (.bvar 0) .default }
  let mut best := 0
  for i in [0:3] do
    let a ← IO.monoNanosNow
    withoutModifyingEnv do
      withOptions (fun o => Elab.async.set o false) do
        addDecl decl
    let b ← IO.monoNanosNow
    best := if i == 0 then b - a else min best (b - a)
  return (s.goals.size, t0, t1, t2, t2 + best)

elab "#vjl_vc_time " e:term : command => liftTermElabM do
  let (n, t0, t1, t2, t3) ← timed e
  let ms (a b : Nat) : Float := (b - a).toFloat / 1000000.0
  logInfo m!"goals: {n}; reduce: {ms t0 t1} ms; split: {ms t1 t2} ms; kernel: {ms t2 t3} ms"

elab "#vjl_vc_kernel " e:term : command => liftTermElabM do
  let (n, _) ← timed e
  logInfo m!"kernel accepts the reduced VC; {n} goals"

end Vjl.Logic.VC
