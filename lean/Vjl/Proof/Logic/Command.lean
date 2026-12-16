/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean.Elab.Tactic.Omega
import Vjl.Proof.Logic.Hint
import Vjl.Proof.Logic.Reify
import Vjl.Proof.Logic.Bridge
import Vjl.Proof.Logic.Frame

open Lean Meta Elab Command

namespace Vjl.Logic

theorem libsOk_nil (ext : List Library) : LibsOk [] ext := fun _ _ _ h => by simp at h

namespace Cmd

structure LoopInfo where
  name : String
  pc : Nat
  phase : Nat
  line : Nat
  handlers : Expr
  live : Array (Nat × String × Expr)

structure HintInfo where
  base : Name
  name : String
  id : Nat
  nvars : Nat
  params : Array (String × Expr)
  ret : Expr
  mods : Array Nat
  loops : Array LoopInfo
  lines : Array Nat
  math : Array Nat := #[]
  olds : Array Nat := #[]
  globals : Nat := 0
  nglob : Nat := 0
  nest : Array (Nat × List Nat) := #[]

structure LoopReg where
  name : String
  pc : Nat
  decl : Name

structure SpecReg where
  hint : HintInfo
  sig : Name
  mods : Array Nat
  pre : Expr
  post : Expr
  variant : Expr
  loops : Array LoopReg := #[]

initialize contractExt : SimplePersistentEnvExtension Name (Array Name) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatMap id }

def isContract (env : Environment) (n : Name) : Bool := (contractExt.getState env).contains n

def registerContract (n : Name) : CoreM Unit :=
  modifyEnv fun env => if isContract env n then env else contractExt.addEntry env n

def getNat (e : Expr) : MetaM Nat := do
  match ← (evalNat (← instantiateMVars e)).run with
  | some n => return n
  | none => throwError "vjl: expected a numeral{indentExpr e}"

def getStr (e : Expr) : MetaM String := do
  match (← whnf (← instantiateMVars e)).consumeMData with
  | .lit (.strVal s) => return s
  | e => throwError "vjl: expected a string literal{indentExpr e}"

def ctorArgs (e : Expr) (c : Name) : MetaM (Array Expr) := do
  let e ← whnf (← instantiateMVars e)
  unless e.isAppOf c do throwError "vjl: expected {c}{indentExpr e}"
  return e.getAppArgs

def pair (e : Expr) : MetaM (Expr × Expr) := do
  let as ← ctorArgs e ``Prod.mk
  return (as[2]!, as[3]!)

def elems (e : Expr) : MetaM (Array Expr) := return (← Reify.listElems (← instantiateMVars e)).toArray

def natLit (n : Nat) : Expr := mkRawNatLit n

def listOf (ty : Expr) (xs : Array Expr) : MetaM Expr := Reify.mkList ty xs.toList

def tyC : Expr := mkConst ``Ty
def liveTy : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``String) (mkConst ``Live)
def slotTy : Expr := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) liveTy

def loopInfo (e : Expr) : MetaM LoopInfo := do
  let as ← ctorArgs e ``LoopHint.mk
  let live ← (← elems as[5]!).mapM fun x => do
    let (s, r) ← pair x
    let (n, l) ← pair r
    return (← getNat s, ← getStr n, ← instantiateMVars l)
  return { name := ← getStr as[0]!, pc := ← getNat as[1]!, line := ← getNat as[2]!,
           phase := ← getNat as[3]!, handlers := ← instantiateMVars as[4]!, live }

def hintInfo (base : Name) (n : Name := base ++ `hint) : Term.TermElabM HintInfo := do
  let some (.defnInfo d) := (← getEnv).find? n
    | throwError "vjl: no hint {n}; regenerate the module with `bin/vjl gen`"
  let .lit (.strVal s) := d.value.consumeMData | throwError "vjl: {n} is not a string literal"
  let stx ← match Parser.runParserCategory (← getEnv) `term s with
    | .ok stx => pure stx
    | .error err => throwError "vjl: cannot parse {n}: {err}"
  let e ← Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType stx (mkConst ``FnHint)
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars e
  let as ← ctorArgs e ``FnHint.mk
  let strTy (x : Expr) : Term.TermElabM (String × Expr) := do
    let (a, b) ← pair x
    return (← getStr a, ← instantiateMVars b)
  let params ← (← elems as[3]!).mapM strTy
  let gparams ← (← elems as[11]!).mapM strTy
  let gidx := (Array.range gparams.size).map (params.size + ·)
  return { base, name := ← getStr as[0]!, id := ← getNat as[1]!, nvars := ← getNat as[2]!,
           params := params ++ gparams, nglob := gparams.size,
           ret := ← instantiateMVars as[4]!, mods := (← (← elems as[5]!).mapM fun x => getNat x) ++ gidx,
           loops := ← (← elems as[6]!).mapM fun x => loopInfo x, lines := ← (← elems as[7]!).mapM fun x => getNat x,
           math := ← (← elems as[8]!).mapM fun x => getNat x, olds := ← (← elems as[9]!).mapM fun x => getNat x,
           globals := ← getNat as[10]!,
           nest := ← (← elems as[12]!).mapM fun x => do
             let (r, p) ← pair x
             return (← getNat r, (← (← elems p).mapM fun y => getNat y).toList) }

def resolveBase (id : Syntax) : Term.TermElabM Name := do
  let n := id.getId ++ `hint
  try
    let c ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id n)
    return c.getPrefix
  catch _ => throwErrorAt id "vjl: no function {id.getId} with a hint (looked for {n})"

def libraryBase (ns : Name) (k : Nat) : MetaM Name := do
  let some (.defnInfo d) := (← getEnv).find? (ns ++ `libraries)
    | throwError "vjl: no {ns ++ `libraries}; regenerate the module with `bin/vjl gen`"
  let some n := (← elems d.value)[k]? | throwError "vjl: {ns ++ `libraries} has no entry {k}"
  return ns ++ Name.mkSimple (← getStr n)

mutual
partial def tyM (t : Expr) : MetaM Expr := do
  let t ← whnf (← instantiateMVars t)
  let some c := t.getAppFn.constName? | throwError "vjl: not a type{indentExpr t}"
  let as := t.getAppArgs
  match c with
  | ``Ty.int | ``Ty.big => return mkConst ``Int
  | ``Ty.bool => return mkConst ``Bool
  | ``Ty.float => return mkConst ``Binary64
  | ``Ty.str => return mkConst ``Vjl.Str
  | ``Ty.nothing | ``Ty.sym => return mkConst ``Unit
  | ``Ty.raw => return mkConst ``Vjl.Value
  | ``Ty.tagged => tyM as[1]!
  | ``Ty.tuple => tyMs as[0]!
  | ``Ty.struct | ``Ty.mstruct => tyMs as[1]!
  | ``Ty.vec | ``Ty.list => return mkApp (mkConst ``List [0]) (← tyM as[0]!)
  | ``Ty.vecvec => return mkApp (mkConst ``List [0]) (mkApp (mkConst ``List [0]) (← tyM as[0]!))
  | _ => throwError "vjl: not a type{indentExpr t}"

partial def tyMs (fs : Expr) : MetaM Expr := do
  let ts ← elems fs
  let mut r := mkConst ``Unit
  for t in ts.reverse do
    r := mkApp2 (mkConst ``Prod [0, 0]) (← tyM t) r
  return r
end

def proj (tys : List Expr) (x : Expr) (i : Nat) : MetaM Expr := do
  match tys, i with
  | t :: ts, 0 =>
    return mkApp3 (mkConst ``Prod.fst [0, 0]) (mkApp (mkConst ``Ty.M) t)
      (mkApp (mkConst ``Ty.Ms) (← listOf tyC ts.toArray)) x
  | t :: ts, k + 1 =>
    proj ts (mkApp3 (mkConst ``Prod.snd [0, 0]) (mkApp (mkConst ``Ty.M) t)
      (mkApp (mkConst ``Ty.Ms) (← listOf tyC ts.toArray)) x) k
  | [], _ => throwError "vjl: projection out of range"

partial def needsConv (t : Expr) : MetaM Bool := do
  let t ← whnf (← instantiateMVars t)
  match t.getAppFn.constName? with
  | some ``Ty.tuple | some ``Ty.struct | some ``Ty.mstruct => return true
  | some ``Ty.tagged | some ``Ty.vec | some ``Ty.vecvec | some ``Ty.list => needsConv t.appArg!
  | _ => return false

def isDictRows (t : Expr) : MetaM Bool := do
  let t ← whnf (← instantiateMVars t)
  unless t.isAppOfArity ``Ty.list 1 do return false
  let e ← whnf t.appArg!
  unless e.isAppOfArity ``Ty.tuple 1 do return false
  let ts ← elems e.appArg!
  unless ts.size == 2 do return false
  ts.allM fun t => return (← whnf t).isAppOfArity ``Ty.int 1

partial def conv (t : Expr) (x : Expr) : MetaM Expr := do
  let t ← whnf (← instantiateMVars t)
  let some c := t.getAppFn.constName? | return x
  match c with
  | ``Ty.tagged => conv t.appArg! x
  | ``Ty.tuple | ``Ty.struct | ``Ty.mstruct =>
    let fs := (← elems t.appArg!).toList
    if c == ``Ty.mstruct then
      if let [f] := fs then
        if ← isDictRows f then return mkApp (mkConst ``IntDict.ofFields) (← proj fs x 0)
    let mut parts : Array Expr := #[]
    for (f, i) in fs.zipIdx do
      parts := parts.push (← conv f (← proj fs x i))
    match parts.back? with
    | none => return mkConst ``Unit.unit
    | some last => parts.pop.foldrM (fun a acc => mkAppM ``Prod.mk #[a, acc]) last
  | ``Ty.vec | ``Ty.list =>
    let e := t.appArg!
    unless ← needsConv e do return x
    let f ← withLocalDeclD `y (← tyM e) fun y => do mkLambdaFVars #[y] (← conv e y)
    mkAppM ``List.map #[f, x]
  | ``Ty.vecvec =>
    let e := t.appArg!
    unless ← needsConv e do return x
    let f ← withLocalDeclD `y (mkApp (mkConst ``List [0]) (← tyM e)) fun y => do
      mkLambdaFVars #[y] (← conv (mkApp (mkConst ``Ty.vec) e) y)
    mkAppM ``List.map #[f, x]
  | _ => return x

def contractDef (base : Name) (s : String) : MetaM (Option Name) := do
  let n := base ++ Name.mkSimple s
  return if (← getEnv).contains n then some n else none

def typed (h : HintInfo) (n : Name) (e : Expr) : MetaM Expr := do
  try
    check e
    return e
  catch _ => throwError "vjl: the contract {n} of {h.name} uses types that `vjl_spec` does not represent yet"

def globalIdx (h : HintInfo) : Array Nat := (Array.range h.nglob).map (h.params.size - h.nglob + ·)

def nestBase (h : HintInfo) : Nat := h.params.size - h.nglob - h.nest.size

def nestOf (h : HintInfo) (i : Nat) : Array Nat :=
  (Array.range h.nest.size).filter fun j => h.nest[j]!.1 == i

def isRoot (h : HintInfo) (i : Nat) : Bool := !(nestOf h i).isEmpty

partial def convDeep (t x : Expr) (subs : List (List Nat × Expr)) : MetaM Expr := do
  if let some (_, e) := subs.find? (·.1.isEmpty) then return e
  if subs.isEmpty then return ← conv t x
  let t ← whnf (← instantiateMVars t)
  match t.getAppFn.constName? with
  | some ``Ty.tuple | some ``Ty.struct =>
    let fs := (← elems t.appArg!).toList
    let mut parts : Array Expr := #[]
    for (f, i) in fs.zipIdx do
      let sub := subs.filterMap fun (p, e) => match p with
        | k :: q => if k == i then some (q, e) else none
        | [] => none
      parts := parts.push (← convDeep f (← proj fs x i) sub)
    match parts.back? with
    | none => return mkConst ``Unit.unit
    | some last => parts.pop.foldrM (fun a acc => mkAppM ``Prod.mk #[a, acc]) last
  | _ => conv t x

def paramVal (h : HintInfo) (tys : List Expr) (xs : Expr) (i : Nat) (cur : Nat → MetaM Expr) : MetaM Expr := do
  let t := (h.params[i]!).2
  unless isRoot h i do return ← conv t (← cur i)
  let subs ← (nestOf h i).toList.mapM fun j => do
    let k := nestBase h + j
    return ((h.nest[j]!).2, ← conv (h.params[k]!).2 (← cur k))
  convDeep t (← proj tys xs i) subs

def defaultPre (h : HintInfo) (tys : List Expr) (xs : Expr) : Term.TermElabM Expr := do
  let some n ← contractDef h.base "requires" | return mkConst ``True
  unless h.globals == h.nglob do throwError "vjl: the hint of {h.name} does not describe its globals"
  registerContract n
  let args ← (h.math ++ globalIdx h).mapM fun i => paramVal h tys xs i (proj tys xs)
  typed h n (mkAppN (mkConst n) args)

def defaultPost (h : HintInfo) (tys : List Expr) (xs₀ xs r : Expr) : Term.TermElabM Expr := do
  let some n ← contractDef h.base "ensures" | return mkConst ``True
  unless h.globals == h.nglob do throwError "vjl: the hint of {h.name} does not describe its globals"
  registerContract n
  let mut args : Array Expr := #[]
  for i in h.math do
    args := args.push (← paramVal h tys xs₀ i (proj tys xs₀))
    if h.olds.contains i then args := args.push (← paramVal h tys xs₀ i (proj tys xs))
  for i in globalIdx h do
    let t := (h.params[i]!).2
    args := args.push (← conv t (← proj tys xs₀ i))
    args := args.push (← conv t (← proj tys xs i))
  args := args.push (← conv h.ret r)
  typed h n (mkAppN (mkConst n) args)

structure Var where
  name : String
  ty : Expr
  val : Expr

def elabIn (vars : Array Var) (stx : Syntax) (expected : Option Expr) : Term.TermElabM Expr := do
  let decls := vars.map fun v => (Name.mkSimple v.name, fun (_ : Array Expr) => pure v.ty)
  withLocalDeclsD decls fun fvs => Term.withoutErrToSorry do
    let e ← Term.elabTermEnsuringType stx expected
    Term.synthesizeSyntheticMVarsNoPostponing
    let e ← instantiateMVars e
    if e.hasExprMVar || e.hasSyntheticSorry then throwErrorAt stx "vjl: the term has unresolved holes{indentExpr e}"
    for c in e.getUsedConstants do
      if let .str p s := c then
        if (s == "requires" || s == "ensures") && (← getEnv).contains (p ++ `hint) then registerContract c
    return e.replaceFVars fvs (vars.map (·.val))

def measureOf (vars : Array Var) (lead : List Nat) (stxs : Array Syntax) : Term.TermElabM Expr := do
  let mut ms : Array Expr := lead.toArray.map natLit
  for s in stxs do
    let e ← elabIn vars s none
    let ty ← whnfR (← inferType e)
    if ty.isConstOf ``Int then ms := ms.push (mkApp (mkConst ``Int.toNat) e)
    else if ty.isConstOf ``Nat then ms := ms.push e
    else throwErrorAt s "vjl: a measure is an Int or a Nat, not{indentExpr ty}"
  listOf (mkConst ``Nat) ms

def addDef (n : Name) (ty val : Expr) : Term.TermElabM Unit := do
  let t ← instantiateMVars ty
  let v ← instantiateMVars val
  let d : DefinitionVal :=
    { name := n, levelParams := [], type := t, value := v, hints := .abbrev, safety := .safe }
  addDecl (Declaration.defnDecl d)

def addThm (n : Name) (ty val : Expr) : Term.TermElabM Unit := do
  let t ← instantiateMVars ty
  let v ← instantiateMVars val
  let d : TheoremVal := { name := n, levelParams := [], type := t, value := v }
  addDecl (Declaration.thmDecl d)

def tysOf (h : HintInfo) : List Expr := (h.params.map (·.2)).toList

def msOf (e : Expr) : Expr := mkApp (mkConst ``Ty.Ms) e

def intValue? (e : Expr) : MetaM (Option Int) := do
  let e ← whnfR (← instantiateMVars e)
  unless e.isAppOfArity ``Value.int 2 do return none
  let x ← instantiateMVars (e.getArg! 1)
  if let some k := x.int? then return some k
  let x ← whnf x
  if x.isAppOfArity ``Int.ofNat 1 then return (natLit? x.appArg!).map Int.ofNat
  if x.isAppOfArity ``Int.negSucc 1 then return (natLit? x.appArg!).map Int.negSucc
  return none
where
  natLit? (e : Expr) : Option Nat := match e.consumeMData with
    | .lit (.natVal n) => some n
    | e => e.nat?

def literalReturns (base : Name) : MetaM (Option (Array Int)) := do
  let some (.defnInfo d) := (← getEnv).find? (base ++ `fn) | return none
  let fn ← whnfR d.value
  unless fn.isAppOfArity ``Fn.mk 2 do return none
  let code ← elems (fn.getArg! 1)
  let stmts ← code.mapM fun s => whnfR s
  let argValue (a : Expr) : MetaM (Option (Array Int)) := do
    let a ← whnfR a
    if a.isAppOfArity ``Arg.const 1 then return (← intValue? a.appArg!).map (#[·])
    unless a.isAppOfArity ``Arg.var 1 do return none
    let some slot ← (evalNat (← instantiateMVars a.appArg!)).run | return none
    let mut out := #[]
    for s in stmts do
      unless s.isAppOfArity ``Stmt.set 2 do continue
      let some dst ← (evalNat (← instantiateMVars (s.getArg! 0))).run | return none
      unless dst == slot do continue
      let r ← whnfR (s.getArg! 1)
      unless r.isAppOfArity ``Rhs.arg 1 do return none
      let a' ← whnfR r.appArg!
      unless a'.isAppOfArity ``Arg.const 1 do return none
      let some k ← intValue? a'.appArg! | return none
      out := out.push k
    return if out.isEmpty then none else some out
  let mut lits : Array Int := #[]
  for s in stmts do
    unless s.isAppOfArity ``Stmt.ret 1 do continue
    let some ks ← argValue s.appArg! | return none
    for k in ks do unless lits.contains k do lits := lits.push k
  return if lits.isEmpty then none else some lits

def readSpec (h : HintInfo) : MetaM SpecReg := do
  let env ← getEnv
  let summary := h.base ++ `summary
  unless env.contains summary do throwError "vjl: no `vjl_spec` for {h.base} yet"
  let fields ← ctorArgs (mkConst summary) ``TSpec.mk
  let sig := h.base ++ `sig
  let mods ← (← elems (mkApp (mkConst ``Sig.mods) (mkConst sig))).mapM getNat
  let loops := h.loops.filterMap fun li =>
    let decl := h.base ++ Name.mkSimple li.name
    if env.contains decl then some { name := li.name, pc := li.pc, decl : LoopReg } else none
  return { hint := h, sig, mods, pre := fields[2]!, post := fields[3]!, variant := fields[4]!, loops }

syntax (name := vjlSpec) "vjl_spec " ident (" returns" (&" fresh")? (" (" ident,+ ")")?)?
  (&" ghost" (ppSpace "(" ident+ " : " term ")")+)? (" modifies" (ppSpace ident)+)?
  (&" apart" (ppSpace ident)+)? (&" distinct" (ppSpace ident)+)? (" requires " term)? (" ensures " term)?
  (" decreasing " term,+)? : command

syntax (name := vjlLoop) "vjl_loop " ident (&" fresh" (ppSpace ident)+)? (&" apart" (ppSpace ident)+)?
  (&" distinct" (ppSpace ident)+)? " invariant " term (" decreasing " term,+)? : command

syntax (name := vjlProgram) "vjl_program" (ppSpace term:max)? : command

syntax (name := vjlWrapping) "vjl_wrapping " ident : command

syntax (name := vjlHint) "#vjl_hint " ident : command

syntax (name := vjlFrame) "#vjl_frame " ident : command

def optArg (s : Syntax) (i : Nat) : Option Syntax := if s.isNone then none else some s[i]!

structure Groups where
  first : Array Syntax := #[]
  apart : Array Syntax := #[]
  distinct : Array (Array Syntax) := #[]

def groupIds (names : Array String) (mode : Nat) (ids : Array Syntax) (g : Groups) : Groups := Id.run do
  let keyword (id : Syntax) (k : Name) : Bool := id.getId == k && !names.contains k.toString
  let mut g := if mode == 2 then { g with distinct := g.distinct.push #[] } else g
  let mut mode := mode
  for id in ids do
    if keyword id `apart then mode := 1
    else if keyword id `distinct then
      mode := 2
      g := { g with distinct := g.distinct.push #[] }
    else if mode == 0 then g := { g with first := g.first.push id }
    else if mode == 1 then g := { g with apart := g.apart.push id }
    else g := { g with distinct := g.distinct.modify (g.distinct.size - 1) (·.push id) }
  return g

def Groups.pairs (g : Groups) : Array Syntax := Id.run do
  let mut out := g.apart
  for ids in g.distinct do
    for i in [0:ids.size] do
      for j in [i + 1:ids.size] do
        out := (out.push ids[i]!).push ids[j]!
  return out

def groupsOf (names : Array String) (first apart distinct : Option (Array Syntax)) : Groups :=
  let g := groupIds names 0 (first.getD #[]) {}
  let g := groupIds names 1 (apart.getD #[]) g
  match distinct with
  | some ids => groupIds names 2 ids g
  | none => g

def ghostDecls (ghosts : Array (Name × Expr)) : Array (Name × (Array Expr → Term.TermElabM Expr)) :=
  ghosts.map fun (n, t) => (n, fun _ => pure t)

def ghostVars (ghosts : Array (Name × Expr)) (gs : Array Expr) : Array Var :=
  (ghosts.zip gs).map fun ((n, t), g) => { name := n.toString, ty := t, val := g }

def ghostBinders (base : Name) : MetaM (Array (Name × Expr)) := do
  let some ci := (← getEnv).find? (base ++ `ghost) | return #[]
  let mut ty := ci.type
  let mut out := #[]
  let mut first := true
  while true do
    let .forallE n d b _ := ty | break
    unless first do out := out.push (n, d)
    first := false
    ty := b
  return out

def buildSpec (h : HintInfo) (sigName : Name) (fresh : Bool) (mods : Array Nat) (apart : Array Expr) (reqStx ensStx : Option Syntax)
    (decStxs : Option (Array Syntax)) (retNames : Array Syntax := #[]) (ghostStx : Array (Name × Syntax) := #[]) :
    Term.TermElabM (Expr × Expr × Expr) := do
  let ghosts ← ghostStx.mapM fun (n, t) => do
    let ty ← Term.elabType t
    Term.synthesizeSyntheticMVarsNoPostponing
    return (n, ← instantiateMVars ty)
  if !ghosts.isEmpty && reqStx.isNone then
    throwError "vjl: ghost parameters of {h.name} need a `requires` that relates them to the arguments"
  let names := h.params.map (·.1)
  let tys := tysOf h
  let contracted := (← contractDef h.base "requires").isSome || (← contractDef h.base "ensures").isSome
  let shapeNames := if contracted then #[] else retNames.map fun id => mkStrLit id.getId.toString
  let sig := mkAppN (mkConst ``Sig.mk) #[← listOf tyC (h.params.map (·.2)),
    ← listOf (mkConst ``String) (names.map mkStrLit), h.ret, ← listOf (mkConst ``Nat) (mods.map natLit),
    toExpr fresh, mkRawNatLit h.nglob,
    ← listOf (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)) apart,
    toExpr h.nest.toList, ← listOf (mkConst ``String) shapeNames]
  addDef sigName (mkConst ``Sig) sig
  let sigC := mkConst sigName
  let paramsE := mkApp (mkConst ``Sig.params) sigC
  let prop := mkSort Level.zero
  let deepVar (n : String) (v : Expr) : MetaM Var := do return { name := n, ty := ← inferType v, val := v }
  let entryVars (xs : Expr) : MetaM (Array Var) := h.params.mapIdxM fun i (n, t) => do
    if isRoot h i then deepVar n (← paramVal h tys xs i (proj tys xs))
    else return { name := n, ty := ← tyM t, val := ← proj tys xs i : Var }
  let pre ← withLocalDeclD `xs (msOf paramsE) fun xs => withLocalDeclsD (ghostDecls ghosts) fun gs => do
    let vars ← entryVars xs
    let body ← match reqStx with
      | some t => elabIn (vars ++ ghostVars ghosts gs) t prop
      | none => defaultPre h tys xs
    unless gs.isEmpty do
      let rel ← mkLambdaFVars (#[xs] ++ gs) body
      addDef (h.base ++ `ghost) (← inferType rel) rel
    let body ← gs.foldrM (fun g b => do
      return mkApp2 (mkConst ``Hyp) (mkStrLit "ghost") (← mkAppM ``Exists #[← mkLambdaFVars #[g] b])) body
    mkLambdaFVars #[xs] body
  let post ← withLocalDeclD `xs₀ (msOf paramsE) fun xs₀ =>
    withLocalDeclD `xs (msOf paramsE) fun xs =>
      withLocalDeclD `r (mkApp (mkConst ``Ty.M) (mkApp (mkConst ``Sig.ret) sigC)) fun r => do
        let mut vars : Array Var := #[]
        for ((n, t), i) in h.params.toList.zipIdx do
          let ty ← tyM t
          if isRoot h i then
            if (nestOf h i).any fun j => mods.contains (nestBase h + j) then
              vars := vars.push (← deepVar ("old_" ++ n) (← paramVal h tys xs₀ i (proj tys xs₀)))
              vars := vars.push (← deepVar n (← paramVal h tys xs₀ i (proj tys xs)))
            else
              vars := vars.push (← deepVar n (← paramVal h tys xs₀ i (proj tys xs₀)))
          else if mods.contains i then
            vars := vars.push { name := "old_" ++ n, ty, val := ← proj tys xs₀ i }
            vars := vars.push { name := n, ty, val := ← proj tys xs i }
          else
            vars := vars.push { name := n, ty, val := ← proj tys xs₀ i }
        for ((n, t), i) in h.params.toList.zipIdx do
          unless vars.any (·.name == "old_" ++ n) || isRoot h i do
            vars := vars.push { name := "old_" ++ n, ty := ← tyM t, val := ← proj tys xs₀ i }
        vars := vars.push { name := "result", ty := ← tyM h.ret, val := r }
        unless retNames.isEmpty do
          let rt ← whnf h.ret
          unless rt.isAppOfArity ``Ty.tuple 1 do
            throwErrorAt retNames[0]! "vjl: {h.name} does not return a tuple; `returns (...)` names tuple components"
          let fs := (← elems rt.appArg!).toList
          unless fs.length == retNames.size do
            throwErrorAt retNames[0]! "vjl: {h.name} returns {fs.length} values, and {retNames.size} names are given"
          for (id, i) in retNames.toList.zipIdx do
            vars := vars.push { name := id.getId.toString, ty := ← tyM fs[i]!, val := ← proj fs r i }
        withLocalDeclsD (ghostDecls ghosts) fun gs => do
          let body ← match ensStx with
            | some t => elabIn (vars ++ ghostVars ghosts gs) t prop
            | none => defaultPost h tys xs₀ xs r
          let body ← match reqStx, gs.isEmpty with
            | some t, false => mkForallFVars gs (← mkArrow (← elabIn ((← entryVars xs₀) ++ ghostVars ghosts gs) t prop) body)
            | _, _ => pure body
          mkLambdaFVars #[xs₀, xs, r] body
  let variant ← withLocalDeclD `xs (msOf paramsE) fun xs => do
    let vars ← h.params.mapIdxM fun i (n, t) => do
      if isRoot h i then deepVar n (← paramVal h tys xs i (proj tys xs))
      else return { name := n, ty := ← tyM t, val := ← proj tys xs i : Var }
    let m ← match decStxs with
      | some ts => measureOf vars [] ts
      | none => listOf (mkConst ``Nat) #[]
    mkLambdaFVars #[xs] m
  return (pre, post, variant)

@[command_elab vjlSpec] def elabSpec : CommandElab := fun stx => liftTermElabM do
  let base ← resolveBase stx[1]
  if (← getEnv).contains (base ++ `summary) then
    throwErrorAt stx[1] "vjl: {base} already has a `vjl_spec`"
  let h ← hintInfo base
  let ret := stx[2]
  let fresh := !ret.isNone && !ret[1].isNone
  let retNames := if ret.isNone || ret[2].isNone then #[] else ret[2][1].getSepArgs
  if !ret.isNone && !fresh && retNames.isEmpty then
    throwErrorAt ret "vjl: `returns` takes `fresh` or names for the tuple components, as in `returns (a, b)`"
  let ghosts := if stx[3].isNone then #[] else
    stx[3][1].getArgs.flatMap fun b => b[1].getArgs.map fun id => (id.getId, b[3])
  let names := h.params.map (·.1)
  for (g, _) in ghosts do
    if names.contains g.toString then throwErrorAt stx[3] "vjl: the ghost {g} has the name of a parameter of {h.name}"
  let modIds := (optArg stx[4] 1).map (·.getArgs)
  let groups := groupsOf names modIds ((optArg stx[5] 1).map (·.getArgs)) ((optArg stx[6] 1).map (·.getArgs))
  let mods ← match modIds with
    | none => pure h.mods
    | some _ => groups.first.mapM fun id => do
      match names.findIdx? (· == id.getId.toString) with
      | some i => pure i
      | none => throwErrorAt id "vjl: {id.getId} is not a parameter of {h.name}; parameters: {names.toList}"
  let mods := mods.flatMap fun i => if isRoot h i then (nestOf h i).map (nestBase h + ·) else #[i]
  let mods := mods ++ (globalIdx h).filter (!mods.contains ·)
  let sigName := base ++ `sig
  let apartIds := groups.pairs
  if groups.apart.size % 2 != 0 then throwErrorAt stx "vjl: `apart` takes pairs `x y` (x does not reach y)"
  let slots ← apartIds.mapM fun id => do
    let some i := names.findIdx? (· == id.getId.toString) | throwErrorAt id "vjl: unknown parameter {id.getId}"
    let ty ← whnf (h.params[i]!.2)
    unless [``Ty.vec, ``Ty.vecvec, ``Ty.mstruct].contains ty.getAppFn.constName! && i < names.size - h.nglob do
      throwErrorAt id "vjl: `apart` needs a mutable parameter"
    return natLit i
  let apart ← (Array.range (slots.size / 2)).mapM fun i => mkAppM ``Prod.mk #[slots[2*i]!, slots[2*i+1]!]
  let (pre, post, variant) ← buildSpec h sigName fresh mods apart (optArg stx[7] 1) (optArg stx[8] 1)
    ((optArg stx[9] 1).map (·.getSepArgs)) retNames ghosts
  let sig := mkConst sigName
  let cutTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``TCut) sig)
  let summary := mkAppN (mkConst ``TSpec.mk) #[mkStrLit h.name, sig, pre, post, variant, ← listOf cutTy #[]]
  addDef (base ++ `summary) (mkConst ``TSpec) summary
  if let some lits ← literalReturns base then
    let missing := lits.filter fun k => (post.find? fun e => e.int? == some k).isNone
    if lits.size > 1 && !missing.isEmpty then
      logWarningAt stx[1] (s!"vjl: {h.name} returns only {lits.toList}, but its postcondition does not mention \
        {missing.toList}; a caller that tests the result must also consider every other value" : String)

@[command_elab vjlWrapping] def elabWrapping : CommandElab := fun stx => liftTermElabM do
  let base ← resolveBase stx[1]
  if (← getEnv).contains (base ++ `wrapping) then throwErrorAt stx[1] "vjl: {base} already has `vjl_wrapping`"
  addDef (base ++ `wrapping) (mkConst ``Bool) (mkConst ``Bool.true)

@[command_elab vjlLoop] def elabLoop : CommandElab := fun stx => liftTermElabM do
  let id := stx[1]
  let (fnId, loopName) ← match id.getId with
    | .str p s => pure (mkIdentFrom id p, s)
    | _ => throwErrorAt id "vjl: expected f.loopN"
  let base ← resolveBase fnId
  let reg ← readSpec (← hintInfo base)
  let h := reg.hint
  let some li := h.loops.find? (·.name == loopName)
    | throwErrorAt id "vjl: {h.name} has no {loopName}; loops: {(h.loops.map (·.name)).toList}"
  if reg.loops.any (·.name == loopName) then throwErrorAt id "vjl: {h.name}.{loopName} is already given"
  let groups := groupsOf (li.live.map (·.2.1)) ((optArg stx[2] 1).map (·.getArgs))
    ((optArg stx[3] 1).map (·.getArgs)) ((optArg stx[4] 1).map (·.getArgs))
  let freshIds := groups.first
  let mut live := li.live
  for fid in freshIds do
    let n := fid.getId.toString
    match live.findIdx? (·.2.1 == n) with
    | none => throwErrorAt fid "vjl: {n} is not live at {h.name}.{loopName}; live: {(live.map (·.2.1)).toList}"
    | some k =>
      let (s, _, l) := live[k]!
      let l ← whnf l
      if l.isAppOfArity ``Live.val 1 then live := live.set! k (s, n, mkApp (mkConst ``Live.fresh) l.appArg!)
      else if l.isAppOfArity ``Live.fresh 1 then pure ()
      else throwErrorAt fid "vjl: {n} is a parameter, not a fresh object"
  let mut liveVars : Array (String × Expr) := #[]
  for (_, n, l) in live do
    let l ← whnf l
    if l.isAppOfArity ``Live.val 1 || l.isAppOfArity ``Live.fresh 1 then liveVars := liveVars.push (n, l.appArg!)
  let liveE ← listOf slotTy (← live.mapM fun (s, n, l) => do
    return mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) liveTy (natLit s)
      (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``String) (mkConst ``Live) (mkStrLit n) l))
  let tys := tysOf h
  let modTys := reg.mods.toList.map fun i => (h.params[i]!).2
  let liveTys := (liveVars.map (·.2)).toList
  let sigC := mkConst reg.sig
  let xsT := msOf (mkApp (mkConst ``Sig.params) sigC)
  let curT := msOf (mkApp (mkConst ``Sig.modTys) sigC)
  let ysT := msOf (mkApp (mkConst ``Live.tys) liveE)
  let modNames := reg.mods.map fun i => (h.params[i]!).1
  let liveNames := liveVars.map (·.1)
  let lead := if h.loops.size > 1 then [li.phase] else []
  let entry := h.params.map fun (n, _) => if modNames.contains n || liveNames.contains n then "old_" ++ n else n
  let (inv, meas) ← withLocalDeclD `xs₀ xsT fun xs₀ => withLocalDeclD `cur curT fun cur =>
    withLocalDeclD `ys ysT fun ys => do
      let mut vars : Array Var := #[]
      for ((_, t), i) in h.params.toList.zipIdx do
        vars := vars.push { name := entry[i]!, ty := ← tyM t, val := ← proj tys xs₀ i }
      for (i, j) in reg.mods.toList.zipIdx do
        let (n, t) := h.params[i]!
        vars := vars.push { name := n, ty := ← tyM t, val := ← proj modTys cur j }
      for i in [0:h.params.size] do
        unless isRoot h i do continue
        let n := (h.params[i]!).1
        let curOf (k : Nat) : MetaM Expr := do
          match reg.mods.toList.idxOf? k with
          | some j => proj modTys cur j
          | none => proj tys xs₀ k
        let v ← paramVal h tys xs₀ i curOf
        let v₀ ← paramVal h tys xs₀ i (proj tys xs₀)
        if (nestOf h i).any fun j => reg.mods.contains (nestBase h + j) then
          vars := vars.push { name := "old_" ++ n, ty := ← inferType v₀, val := v₀ }
        vars := vars.push { name := n, ty := ← inferType v, val := v }
      for ((n, t), k) in liveVars.toList.zipIdx do
        vars := vars.push { name := n, ty := ← tyM t, val := ← proj liveTys ys k }
      for ((n, t), i) in h.params.toList.zipIdx do
        unless vars.any (·.name == "old_" ++ n) || isRoot h i do
          vars := vars.push { name := "old_" ++ n, ty := ← tyM t, val := ← proj tys xs₀ i }
      let ghosts ← ghostBinders base
      let inv ← withLocalDeclsD (ghostDecls ghosts) fun gs => do
        let i ← elabIn (vars ++ ghostVars ghosts gs) stx[6] (mkSort Level.zero)
        if gs.isEmpty then pure i
        else
          let rel := ((← getConstInfo (base ++ `ghost)).value!).beta (#[xs₀] ++ gs)
          mkForallFVars gs (← mkArrow rel i)
      let meas ← match optArg stx[7] 1 with
        | some ts => measureOf vars lead ts.getSepArgs
        | none => listOf (mkConst ``Nat) (lead.toArray.map natLit)
      return (← mkLambdaFVars #[xs₀, cur, ys] inv, ← mkLambdaFVars #[xs₀, cur, ys] meas)
  let apartIds := groups.pairs
  let mut apartSlots : Array Nat := #[]
  for aid in apartIds do
    let n := aid.getId.toString
    match live.find? (·.2.1 == n) with
    | some (sl, _, _) => apartSlots := apartSlots.push sl
    | none => throwErrorAt aid "vjl: {n} is not live at {h.name}.{loopName}; live: {(live.map (·.2.1)).toList}"
  if groups.apart.size % 2 == 1 then
    throwErrorAt stx "vjl: `apart` takes pairs `x y` (x does not reach y)"
  let mut pairs : Array Expr := #[]
  for i in [0:apartSlots.size / 2] do
    pairs := pairs.push (mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat) (mkConst ``Nat)
      (natLit apartSlots[2 * i]!) (natLit apartSlots[2 * i + 1]!))
  let apartE ← listOf (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkConst ``Nat)) pairs
  let entryE ← listOf (mkConst ``String)
    (if entry == h.params.map (·.1) then #[] else entry.map mkStrLit)
  let frame ← withLocalDeclD `xs₀ xsT fun xs₀ => withLocalDeclD `cur curT fun cur =>
    withLocalDeclD `ys ysT fun ys => mkLambdaFVars #[xs₀, cur, ys] (mkConst ``True)
  let cut := mkAppN (mkConst ``TCut.mk) #[sigC, mkStrLit loopName, natLit h.nvars, liveE, inv, meas,
    li.handlers, apartE, entryE, frame]
  let decl := base ++ Name.mkSimple loopName
  addDef decl (mkApp (mkConst ``TCut) sigC) cut

def calls (code : Array Expr) : MetaM (Array Nat) := do
  let mut out := #[]
  for s in code do
    let s ← whnfR s
    if s.isAppOfArity ``Stmt.set 2 then
      let r ← whnfR (s.getArg! 1)
      if r.isAppOfArity ``Rhs.call 2 then out := out.push (← getNat (r.getArg! 0))
  return out

partial def pathBound (codes : Array (Array Expr)) (callees : Array (Array Nat)) (spec : Nat → Bool)
    (f : Nat) (active : List Nat) : MetaM Nat := do
  if active.contains f then throwError "vjl: function {f} is recursive and needs a `vjl_spec`"
  let mut total := codes[f]!.size + 1
  for g in callees[f]! do
    unless spec g do total := total + (← pathBound codes callees spec g (f :: active))
  return total

def reach (callees : Array (Array Nat)) (f : Nat) : Array Bool := Id.run do
  let mut seen := Array.replicate callees.size false
  let mut stack := #[f]
  while h : stack.size > 0 do
    let g := stack[stack.size - 1]
    stack := stack.pop
    if seen[g]! then continue
    seen := seen.set! g true
    for k in callees[g]! do stack := stack.push k
  return seen

def ranks (callees : Array (Array Nat)) : Array Nat := Id.run do
  let n := callees.size
  let rs := (Array.range n).map (reach callees)
  let mut out := #[]
  for f in [0:n] do
    let mut seen : Array Nat := #[]
    for g in [0:n] do
      if rs[f]![g]! then
        let rep := (List.range n).find? (fun k => rs[g]![k]! && rs[k]![g]!) |>.getD g
        unless seen.contains rep do seen := seen.push rep
    out := out.push seen.size
  return out

def progHints (body : Expr) : Term.TermElabM (Array (Option HintInfo)) := do
  let P ← whnfD body
  unless P.isAppOfArity ``Program.mk 3 do return #[]
  let fs ← elems (P.getArg! 0)
  fs.mapM fun f => do
    let some c := f.getAppFn.constName? | return none
    let n := c.getPrefix ++ `hint
    unless (← getEnv).contains n do return none
    try return some (← hintInfo c.getPrefix n) catch _ => return none

partial def relocate (ref : Syntax) : Syntax → Syntax
  | .node _ k as => .node (SourceInfo.fromRef ref) k (as.map (relocate ref))
  | .atom _ v => .atom (SourceInfo.fromRef ref) v
  | .ident _ r v p => .ident (SourceInfo.fromRef ref) r v p
  | .missing => .missing

def defaultLoops (ref : Syntax) (hints : Array (Option HintInfo)) : CommandElabM Unit := do
  let ns ← getCurrNamespace
  if let some c := (← getEnv).find? (ns ++ `Claims) then
    for n in c.value!.getUsedConstants do
      unless n.isStr && n.getString! == "Claim" do continue
      let base := n.getPrefix
      if (← getEnv).contains (base ++ `summary) then continue
      unless (← getEnv).contains (base ++ `hint) do continue
      withRef ref <| elabCommand (← `(command| vjl_spec $(mkIdent base):ident))
  for hint in hints do
    let some h := hint | continue
    unless (← getEnv).contains (h.base ++ `summary) do continue
    for li in h.loops do
      let cut := h.base ++ Name.mkSimple li.name
      if (← getEnv).contains cut then continue
      let n := cut ++ `default
      let some (.defnInfo d) := (← getEnv).find? n | continue
      let .lit (.strVal s) := d.value.consumeMData | continue
      match Parser.runParserCategory (← getEnv) `command s with
      | .ok cmd => withRef ref <| elabCommand (relocate ref cmd)
      | .error err => logWarningAt ref m!"vjl: cannot parse {n}: {err}"

def addObligations (r : SpecReg) (svc : Expr) : TermElabM Unit := do
  let base := r.hint.base
  let whole := base ++ `Obligations
  addDef whole (mkSort .zero) svc
  let segments := #[`entry] ++ r.loops.map (Name.mkSimple ·.name)
  let mut binders := #[]
  for segment in segments, k in [:segments.size] do
    let name := base ++ segment ++ `Obligations
    let part := mkAppN (mkConst ``SVC.part) (svc.getAppArgs.push (natLit k))
    addDef name (mkSort .zero) part
    binders := binders.push (segment, fun _ => pure (mkConst name))
  withLocalDeclsD binders fun hs => do
    let sig := mkConst r.sig
    let supported ← whnfD (mkApp2 (mkConst ``allObj)
      (mkApp (mkConst ``Sig.params) sig) (mkApp (mkConst ``Sig.mods) sig))
    let mut pf := mkConst ``True.intro
    let mut ty := mkConst ``True
    if supported.isConstOf ``Bool.true then
      for h in hs.reverse do
        let part ← inferType h
        pf := mkApp4 (mkConst ``And.intro) part ty h pf
        ty := mkApp2 (mkConst ``And) part ty
    else
      pf := hs[0]!
    addThm (base ++ `of_segments) (← mkForallFVars hs (mkConst whole)) (← mkLambdaFVars hs pf)

def programHints (stx : Syntax) : TermElabM (Expr × Array (Option HintInfo)) := do
  let P ← match optArg stx[1] 0 with
    | some t => Term.elabTerm t none
    | none => Term.elabTerm (mkIdent `prog) none
  Term.synthesizeSyntheticMVarsNoPostponing
  let P ← instantiateMVars P
  let hints ← forallTelescope (← inferType P) fun exts _ => progHints (mkAppN P exts)
  return (P, hints)

def programCore (P : Expr) (hs : Array (Option HintInfo)) : TermElabM Unit := do
  let ns ← getCurrNamespace
  let env ← getEnv
  let regs ← hs.filterMapM fun
    | some h => if env.contains (h.base ++ `summary) then some <$> readSpec h else pure none
    | none => pure none
  if regs.isEmpty then throwError "vjl: no `vjl_spec` given"
  forallTelescope (← inferType P) fun exts _ => do
    let body := mkAppN P exts
    let lines : Nat → Option (List Nat) := fun f => (hs[f]?).join.map (·.lines.toList)
    let R ← Reify.program exts body lines
    if R.hasFVar then throwError "vjl: the program depends on its parameters outside primitives"
    let rName := ns ++ `tprog
    addDef rName (mkConst ``RProg) R
    let extL ← listOf (mkConst ``Library) exts
    let lhs := mkApp2 (mkConst ``RProg.denote) extL (mkConst rName)
    let wf := mkApp (mkConst ``RProg.wfB) (mkConst rName)
    let den := mkApp4 (mkConst ``And.intro) (← mkEq lhs body) (← mkEq wf (mkConst ``Bool.true))
      (← mkEqRefl body) (← mkEqRefl (mkConst ``Bool.true))
    addThm (rName ++ `denotes) (← mkForallFVars exts (mkApp3 (mkConst ``RProg.Denotes) (mkConst rName) extL body))
      (← mkLambdaFVars exts den)
    let fns ← elems ((← whnfR R).getArg! 0)
    let codes ← fns.mapM fun fn => do elems ((← whnfR fn).getArg! 1)
    let callees ← codes.mapM fun c => calls c
    let specIds := regs.map (·.hint.id)
    let spec := fun g => specIds.contains g
    let mut fuel := 0
    for r in regs do
      fuel := max fuel (← pathBound codes callees spec r.hint.id [])
    let mut libs : Array Expr := #[]
    for k in [0:exts.size] do
      let lname ← libraryBase ns k
      let s ← try
          let lh ← hintInfo lname
          let sigName := lname ++ `sig
          let (pre, post, variant) ← buildSpec lh sigName false lh.mods #[] none none none
          let s := mkAppN (mkConst ``TSpec.mk) #[mkStrLit lh.name, mkConst sigName, pre, post, variant,
            ← listOf (mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``TCut) (mkConst sigName))) #[]]
          addDef (lname ++ `tspec) (mkConst ``TSpec) s
          pure (mkConst (lname ++ `tspec))
        catch e =>
          logWarning m!"vjl: {lname.getString!} has no typed contract: {e.toMessageData}"
          pure (mkConst ``TSpec.unknown)
      libs := libs.push s
    let wraps := regs.filterMap fun r => if env.contains (r.hint.base ++ `wrapping) then some (natLit r.hint.id) else none
    let specTy := mkApp (mkConst ``Option [0]) (mkConst ``TSpec)
    let none_ := mkApp (mkConst ``Option.none [0]) (mkConst ``TSpec)
    let some_ (e : Expr) := mkApp2 (mkConst ``Option.some [0]) (mkConst ``TSpec) e
    let tspecOf (r : SpecReg) (cuts : Array (Nat × Expr)) : MetaM Expr := do
      let sigC := mkConst r.sig
      let cutTy := mkApp2 (mkConst ``Prod [0, 0]) (mkConst ``Nat) (mkApp (mkConst ``TCut) sigC)
      let l ← listOf cutTy (cuts.map fun (pc, c) => mkApp4 (mkConst ``Prod.mk [0, 0]) (mkConst ``Nat)
        (mkApp (mkConst ``TCut) sigC) (natLit pc) c)
      return mkAppN (mkConst ``TSpec.mk) #[mkStrLit r.hint.name, sigC, r.pre, r.post, r.variant, l]
    let annotOf (specs : Array Expr) : MetaM Expr := do
      return mkAppN (mkConst ``TAnnot.mk) #[← listOf specTy specs, ← listOf (mkConst ``TSpec) libs,
        ← listOf (mkConst ``Nat) ((ranks callees).map natLit), natLit fuel, ← listOf (mkConst ``Nat) wraps]
    let mut bare : Array Expr := Array.replicate fns.size none_
    for r in regs do
      bare := bare.set! r.hint.id (some_ (← tspecOf r #[]))
    let mut specs : Array Expr := Array.replicate fns.size none_
    for r in regs do
      let h := r.hint
      let sigC := mkConst r.sig
      let mut fcuts : Array Frame.Cut := #[]
      for l in r.loops do
        let args ← ctorArgs (mkConst l.decl) ``TCut.mk
        let mut slots := #[]
        let mut names := #[]
        for x in ← elems args[3]! do
          let (slot, rest) ← pair x
          let (nm, lv) ← pair rest
          let lv ← whnf lv
          unless lv.isAppOfArity ``Live.param 1 do
            slots := slots.push (← getNat slot)
            names := names.push (← getStr nm)
        fcuts := fcuts.push { name := l.name, slots, names, fields := args.extract 0 9, frame := args[9]! }
      let curNames := r.mods.map fun i => (h.params[i]!).1
      let segment (cs : Array Expr) (k : Nat) : MetaM Expr := do
        let s ← tspecOf r (r.loops.zip cs |>.map fun (l, c) => (l.pc, c))
        let A ← annotOf (bare.set! h.id (some_ s))
        return mkAppN (mkConst ``SVC.part) #[mkConst rName, A, natLit h.id, natLit k]
      let fs ← Frame.frames h.name fcuts curNames segment
      let mut cuts : Array (Nat × Expr) := #[]
      for (l, c, fr) in r.loops.zip (fcuts.zip fs) do
        let cutName := l.decl ++ `cut
        addDef cutName (mkApp (mkConst ``TCut) sigC) (Frame.withFrame c fr)
        cuts := cuts.push (l.pc, mkConst cutName)
      addDef (h.base ++ `tspec) (mkConst ``TSpec) (← tspecOf r cuts)
      specs := specs.set! h.id (some_ (mkConst (h.base ++ `tspec)))
      for li in h.loops do
        unless r.loops.any (·.name == li.name) do
          logWarning m!"vjl: {h.name}.{li.name} (line {li.line}) has no `vjl_loop`"
    let aName := ns ++ `tannot
    addDef aName (mkConst ``TAnnot) (← annotOf specs)
    for r in regs do
      let h := r.hint
      let s := mkConst (h.base ++ `tspec)
      let vc := mkAppN (mkConst ``Vjl.VC) #[body, mkApp (mkConst ``TAnnot.toAnnot) (mkConst aName), natLit h.id,
        mkApp (mkConst ``TSpec.toFnSpec) s]
      let tvc := h.base ++ `TVC
      let libsOk := mkApp2 (mkConst ``LibsOk) (mkApp (mkConst ``TAnnot.libs) (mkConst aName)) extL
      let vcL ← if exts.isEmpty then pure vc else mkArrow libsOk vc
      addDef tvc (mkSort Level.zero) (← mkForallFVars exts vcL)
      let svc := mkApp3 (mkConst ``SVC) (mkConst rName) (mkConst aName) (natLit h.id)
      addObligations r svc
      let pf ← withLocalDeclD `H svc fun H => withLocalDeclD `hL libsOk fun hLv => do
        let hR := mkAppN (mkConst (rName ++ `denotes)) exts
        let hL := if exts.isEmpty then mkApp (mkConst ``libsOk_nil) extL else hLv
        let sound ← mkAppOptM ``SVC.sound #[some body, some extL, some (mkConst rName), some (mkConst aName),
          some (natLit h.id), some hR, some hL, some H]
        let pf := mkApp2 sound s (← mkEqRefl (mkApp2 (mkConst ``Option.some [0]) (mkConst ``TSpec) s))
        let pf ← if exts.isEmpty then pure pf else mkLambdaFVars #[hLv] pf
        mkLambdaFVars #[H] (← mkLambdaFVars exts pf)
      addThm (h.base ++ `of_svc) (← mkArrow svc (mkConst tvc)) pf

@[command_elab vjlProgram] def elabProgram : CommandElab := fun stx => do
  let (P, hints) ← liftTermElabM (programHints stx)
  defaultLoops stx hints
  liftTermElabM (programCore P hints)

@[command_elab vjlHint] def elabHint : CommandElab := fun stx => liftTermElabM do
  let h ← hintInfo (← resolveBase stx[1])
  let ty (t : Expr) : MetaM MessageData := return m!"{← ppExpr t}"
  let mut msg := m!"{h.name} (function {h.id}, {h.nvars} slots)"
  for (n, t) in h.params do msg := msg ++ m!"\n  {n} : {← ty t}"
  msg := msg ++ m!"\n  returns {← ty h.ret}; modifies {h.mods.toList}"
  if let some lits ← literalReturns h.base then msg := msg ++ m!"\n  every return is one of {toString lits.toList}"
  for l in h.loops do
    msg := msg ++ m!"\n  {l.name} at pc {l.pc}, line {l.line}:"
    for (s, n, k) in l.live do msg := msg ++ m!"\n    {n} (slot {s}) : {← ppExpr k}"
  logInfo msg

def tupleOf (tys vals : Array Expr) : MetaM Expr := do
  let mut acc := mkConst ``Unit.unit
  let mut rest : Array Expr := #[]
  for (t, v) in (tys.zip vals).reverse do
    acc := mkApp4 (mkConst ``Prod.mk [0, 0]) (mkApp (mkConst ``Ty.M) t)
      (mkApp (mkConst ``Ty.Ms) (← listOf tyC rest)) v acc
    rest := #[t] ++ rest
  return acc

@[command_elab vjlFrame] def elabFrame : CommandElab := fun stx => liftTermElabM do
  let id := stx[1]
  let (fnId, loopName) ← match id.getId with
    | .str p s => pure (mkIdentFrom id p, s)
    | _ => throwErrorAt id "vjl: expected f.loopN"
  let base ← resolveBase fnId
  let cut := base ++ Name.mkSimple loopName ++ `cut
  unless (← getEnv).contains cut do throwErrorAt id "vjl: no {cut}; `vjl_program` defines it"
  let args ← ctorArgs (mkConst cut) ``TCut.mk
  let sig := args[0]!
  let xsT ← elems (mkApp (mkConst ``Sig.params) sig)
  let curT ← elems (mkApp (mkConst ``Sig.modTys) sig)
  let ysT ← elems (mkApp (mkConst ``Live.tys) args[3]!)
  let entry ← (← elems args[8]!).mapM fun e => getStr e
  let xsN ← if entry.isEmpty then (← elems (mkApp (mkConst ``Sig.names) sig)).mapM fun e => getStr e
    else pure entry
  let curN ← (← elems (mkApp (mkConst ``Sig.modNames) sig)).mapM fun e => getStr e
  let ysN ← (← elems (mkApp (mkConst ``Live.names) args[3]!)).mapM fun e => getStr e
  let decls := (xsN.zip xsT ++ curN.zip curT ++ ysN.zip ysT).map fun (n, t) =>
    (Name.mkSimple n, fun _ => do return (← (VC.red (mkApp (mkConst ``Ty.M) t)).run {}).1)
  withLocalDeclsD decls fun vs => do
    let xs ← tupleOf xsT (vs.extract 0 xsT.size)
    let cur ← tupleOf curT (vs.extract xsT.size (xsT.size + curT.size))
    let ys ← tupleOf ysT (vs.extract (xsT.size + curT.size) vs.size)
    let (body, _) ← (VC.red (args[9]!.beta #[xs, cur, ys])).run {}
    let parts ← Frame.hypParts body
    if parts.isEmpty then
      logInfo m!"{loopName}: nothing is kept from before the loop"
      return
    let mut msg := m!"{loopName} keeps:"
    for ((n, p), i) in parts.zipIdx do
      let same := parts.filter (·.1 == n)
      let k := ((parts.extract 0 i).filter (·.1 == n)).size + 1
      let m := if same.size == 1 then n else n ++ VC.subscript k
      msg := msg ++ m!"\n  {m} : {← ppExpr p}"
    logInfo msg

end Cmd

end Vjl.Logic
