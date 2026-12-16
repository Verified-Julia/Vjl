/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage

open Lean Meta Elab Command Tactic

namespace Vjl.Logic.Model

def AllIn {α : Type} (l : List α) (P : α → Prop) : Prop := ∀ x ∈ l, P x

section Laws

variable {α : Type} {P : α → Prop}

theorem AllIn.slice {l : List α} (h : AllIn l P) (a b : Int) : AllIn (Vjl.slice l a b) P :=
  fun x hx => h x (List.mem_of_mem_drop (List.mem_of_mem_take hx))

theorem AllIn.take {l : List α} (h : AllIn l P) (n : Nat) : AllIn (l.take n) P :=
  fun x hx => h x (List.mem_of_mem_take hx)

theorem AllIn.drop {l : List α} (h : AllIn l P) (n : Nat) : AllIn (l.drop n) P :=
  fun x hx => h x (List.mem_of_mem_drop hx)

theorem AllIn.append {l m : List α} (hl : AllIn l P) (hm : AllIn m P) : AllIn (l ++ m) P :=
  fun x hx => (List.mem_append.mp hx).elim (hl x) (hm x)

theorem AllIn.cons {a : α} {l : List α} (ha : P a) (hl : AllIn l P) : AllIn (a :: l) P :=
  fun x hx => (List.mem_cons.mp hx).elim (fun e => e ▸ ha) (hl x)

theorem AllIn.nil : AllIn ([] : List α) P := fun _ hx => absurd hx List.not_mem_nil

theorem AllIn.set {l : List α} {v : α} (hl : AllIn l P) (hv : P v) (i : Nat) : AllIn (l.set i v) P :=
  fun x hx => (List.mem_or_eq_of_mem_set hx).elim (hl x) (fun e => e ▸ hv)

theorem AllIn.replicate {v : α} (hv : P v) (n : Nat) : AllIn (List.replicate n v) P :=
  fun _ hx => (List.eq_of_mem_replicate hx) ▸ hv

theorem AllIn.reverse {l : List α} (hl : AllIn l P) : AllIn l.reverse P :=
  fun x hx => hl x (List.mem_reverse.mp hx)

end Laws

theorem inRange_zero (t : IntTy) : t.InRange 0 := by cases t <;> decide

theorem inRange_length {α : Type} {t : IntTy} {l m : List α} (h : t.InRange (m.length : Int))
    (hle : l.length ≤ m.length) : t.InRange (l.length : Int) :=
  ⟨Int.le_trans (inRange_zero t).1 (Int.natCast_nonneg _), Int.le_trans (Int.ofNat_le.mpr hle) h.2⟩

theorem length_drop_le {α : Type} (n : Nat) (l : List α) : (l.drop n).length ≤ l.length := by
  rw [List.length_drop]
  exact Nat.sub_le _ _

theorem length_take_le {α : Type} (n : Nat) (l : List α) : (l.take n).length ≤ l.length := by
  rw [List.length_take]
  exact Nat.min_le_right _ _

theorem length_slice_le {α : Type} (l : List α) (a b : Int) : (Vjl.slice l a b).length ≤ l.length :=
  Nat.le_trans (length_take_le _ _) (length_drop_le _ _)

theorem length_set_le {α : Type} (l : List α) (i : Nat) (v : α) : (l.set i v).length ≤ l.length :=
  Nat.le_of_eq (List.length_set ..)

theorem length_reverse_le {α : Type} (l : List α) : l.reverse.length ≤ l.length := Nat.le_of_eq List.length_reverse

theorem refutes_of {o : Contract.Outcome Bool} {h f d M : Prop} (eh : o.Holds ↔ h) (ef : o.Refutes ↔ f)
    (ed : o.defined ↔ d) (hm : h ↔ M) (hd : d) : f ↔ ¬M := by
  rw [← ef, ← hm, ← eh]
  have defined := ed.mpr hd
  unfold Contract.Outcome.Refutes Contract.Outcome.Holds
  cases o.value <;> simp [defined]

theorem inRange_idx_of {t : IntTy} {l : List Int} (h : AllIn l t.InRange) (i : Int) : t.InRange l⟦i⟧ := by
  unfold idx
  rw [List.getD_eq_getElem?_getD]
  cases hx : l[(i - 1).toNat]? with
  | none => exact inRange_zero t
  | some x => exact h x (List.mem_of_getElem? hx)

register_option vjl.modelBudget : Nat := {
  defValue := 2000
  descr := "heartbeats (in thousands) the arithmetic check of one side condition of a model may use"
}

structure Entry where
  spec : Name
  stmt : Name
  thm : Name
  label : String
  hyp : Name
  deriving Inhabited

initialize modelExt : SimplePersistentEnvExtension Entry (Array Entry) ←
  registerSimplePersistentEnvExtension { addEntryFn := Array.push, addImportedFn := Array.flatMap id }

def entries (env : Environment) : Array Entry := modelExt.getState env

structure SpecName where
  ns : Name
  fn : String
  sig : String
  holds : Bool
  deriving Inhabited

def specParts : Name → List String → Option (Name × List String)
  | .str p "Specs", acc => some (p, acc)
  | .str p s, acc => specParts p (s :: acc)
  | _, _ => none

def specName? (env : Environment) (c : Name) : Option SpecName := do
  let (ns, fn :: _) ← specParts c [] | none
  let some (.defnInfo d) := env.find? (c ++ `signature) | none
  let .lit (.strVal sig) := d.value | none
  let ci ← env.find? c
  some { ns, fn, sig, holds := ci.type.getForallBody.isProp }

def definedness (env : Environment) (spec : Name) : Name :=
  match specName? env spec with
  | some s => spec ++ (if s.holds then `d else `ok)
  | none => spec ++ `ok

inductive Comp where
  | int (t : Name)
  | plain
  | vec (c : Comp)
  | tuple (cs : List Comp)
  deriving Inhabited

def intNames : List String := ["i8", "i16", "i32", "i64", "i128", "u8", "u16", "u32", "u64", "u128"]

mutual
partial def parseComp : List String → Option (Comp × List String)
  | "vec" :: rest => do
    let (c, r) ← parseComp rest
    return (.vec c, r)
  | "type" :: _ :: rest => some (.plain, rest)
  | t :: rest =>
    if t.startsWith "tuple" then do
      let n ← (t.drop 5).toString.toNat?
      let (cs, r) ← parseComps n rest
      return (.tuple cs, r)
    else if intNames.contains t then some (.int (`Vjl.IntTy ++ Name.mkSimple t), rest)
    else some (.plain, rest)
  | [] => none

partial def parseComps : Nat → List String → Option (List Comp × List String)
  | 0, r => some ([], r)
  | n + 1, r => do
    let (c, r) ← parseComp r
    let (cs, r) ← parseComps n r
    return (c :: cs, r)
end

def signature (sig : String) (arity : Nat) : List Comp :=
  if sig == "noargs" then [] else
  let parts := (sig.splitOn "__").map fun s =>
    match parseComp (s.splitOn "_") with
    | some (c, []) => c
    | _ => .plain
  if parts.length == arity then parts else List.replicate arity .plain

def inRange (t : Name) (x : Expr) : Expr := mkApp2 (mkConst ``IntTy.InRange) (mkConst t) x

def conj (ps : Array Expr) : Expr :=
  match ps.back? with
  | none => mkConst ``True
  | some last => ps.pop.foldr (fun p acc => mkApp2 (mkConst ``And) p acc) last

partial def invariants (c : Comp) (x : Expr) : MetaM (Array (String × Expr)) := do
  match c with
  | .plain => return #[]
  | .int t => return #[("range", inRange t x)]
  | .vec e =>
    let ty ← whnfR (← inferType x)
    unless ty.isAppOfArity ``List 1 do return #[]
    let len ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.length #[x]]
    let each ← withLocalDeclD `x ty.appArg! fun y => do
      let ps ← invariants e y
      if ps.isEmpty then return none
      some <$> mkForallFVars #[y] (← mkArrow (← mkAppM ``Membership.mem #[x, y]) (conj (ps.map (·.2))))
    let len := ("len", inRange ``IntTy.i64 len)
    return match each with
      | some p => #[("elems", p), len]
      | none => #[len]
  | .tuple cs =>
    let mut out := #[]
    let mut rest := x
    for (c, i) in cs.zipIdx do
      let part ← if i + 1 == cs.length then pure rest else mkAppM ``Prod.fst #[rest]
      out := out ++ (← invariants c part).map fun (n, p) => (s!"{i + 1}_{n}", p)
      if i + 1 < cs.length then rest ← mkAppM ``Prod.snd #[rest]
    return out

def statementOf (e : Entry) : MetaM Expr := do
  let some (.defnInfo d) := (← getEnv).find? e.stmt | throwError "vjl_model: no statement {e.stmt}"
  return d.value

def program (env : Environment) (spec : Name) : Name := ((specName? env spec).map (·.ns)).getD .anonymous

partial def reaches (env : Environment) (e : Expr) (target : Name) (seen : Array Name := #[]) : MetaM Bool := do
  for c in e.getUsedConstants do
    if c == target then return true
    if seen.contains c then continue
    if let some en := (entries env).find? (·.spec == c) then
      let s ← statementOf en
      if ← reaches env s target (seen.push c) then return true
  return false

def resolveSpec (id : Syntax) : TermElabM Name := do
  let n := id.getId
  let attempt (m : Name) : TermElabM (Option Name) := do
    try
      let c ← realizeGlobalConstNoOverloadWithInfo (mkIdentFrom id m)
      return if (specName? (← getEnv) c).isSome then some c else none
    catch _ => return none
  for m in [n, `Specs ++ n, `Specs ++ n ++ `value, n ++ `value] do
    if let some c ← attempt m then return c
  let env ← getEnv
  let fn := n.toString (escape := false)
  let mut found : Array Name := #[]
  let mut p ← getCurrNamespace
  while true do
    if let some idx := env.getModuleIdxFor? (p ++ `Claims) then
      for c in env.header.moduleData[idx.toNat]!.constNames do
        if let some s := specName? env c then
          if s.ns == p && s.fn == fn then found := found.push c
    if p.isAnonymous then break
    p := p.getPrefix
  match found with
  | #[c] => return c
  | #[] => throwErrorAt id "vjl_model: {n} is not a @spec function of the program; write it as Specs.{n}.<signature>"
  | cs => throwErrorAt id "vjl_model: {n} has several signatures; name one of {cs.toList}"

syntax (name := vjlModel) "vjl_model " ident " => " term (" requires " term)? (" by " Lean.Parser.Tactic.tacticSeq)? : command

def labelFor (env : Environment) (spec : Name) : String × Name :=
  match specName? env spec with
  | none => (spec.toString ++ ".model", `model)
  | some s =>
    let taken := (entries env).any fun e => (specName? env e.spec).any (·.fn == s.fn)
    let tail := if taken then s!"{s.fn}.{s.sig}{if s.holds then ".holds" else ""}" else s.fn
    (tail ++ ".model", Name.mkSimple ((tail.replace "." "_") ++ "_model"))

def statement (spec : Name) (model : Expr) (cond? : Option Syntax) : TermElabM Expr := do
  let ty ← inferType (mkConst spec)
  forallTelescopeReducing ty fun xs ret => do
    let lhs := mkAppN (mkConst spec) xs
    let rhs := (mkAppN model xs).headBeta
    let eqn ← if ret.isProp then mkAppM ``Iff #[lhs, rhs] else mkEq lhs rhs
    let dname := definedness (← getEnv) spec
    let concl ← match (← getEnv).find? dname with
      | some ci =>
        let d := mkAppN (mkConst dname) xs
        let dty ← whnfR (← instantiateForall ci.type xs)
        let d ← if dty.isConstOf ``Bool then mkEq d (mkConst ``Bool.true) else pure d
        pure (mkApp2 (mkConst ``And) eqn d)
      | none => pure eqn
    let names ← xs.mapM fun x => return (← x.fvarId!.getDecl).userName.eraseMacroScopes.toString
    let hyps ← match cond? with
      | some stx =>
        let p ← Term.withoutErrToSorry do
          let p ← Term.elabTermEnsuringType stx (mkSort .zero)
          Term.synthesizeSyntheticMVarsNoPostponing
          instantiateMVars p
        if p.hasExprMVar then throwErrorAt stx "vjl_model: the condition has unresolved holes{indentExpr p}"
        pure ((Stage.conjuncts p).toArray.filter (!·.isConstOf ``True) |>.mapIdx fun i q => (s!"pre{i + 1}", q))
      | none => do
        let s := (specName? (← getEnv) spec).get!
        let comps := signature s.sig xs.size
        let mut out := #[]
        for (x, c, n) in xs.zip (comps.toArray.zip names) do
          out := out ++ (← invariants c x).map fun (k, q) => (s!"{n}_{k}", q)
        if let some ci := (← getEnv).find? (spec ++ `eq) then
          if let .forallE _ dom _ _ ← whnfR (← instantiateForall ci.type xs) then
            out := out.push ("domain", dom)
        pure out
    let decls := hyps.map fun (n, q) => (Name.mkSimple n, fun (_ : Array Expr) => pure q)
    withLocalDeclsD decls fun hs => mkForallFVars (xs ++ hs) concl

def proveBy (stmt : Expr) (tac : Syntax) : TermElabM Expr := do
  let stx := mkNode ``Lean.Parser.Term.byTactic #[mkAtom "by", tac]
  Term.withoutErrToSorry do
    let pf ← Term.elabTermEnsuringType stx stmt
    Term.synthesizeSyntheticMVarsNoPostponing
    let pf ← instantiateMVars pf
    if pf.hasExprMVar then throwErrorAt tac "vjl_model: the proof leaves goals open"
    return pf

@[command_elab vjlModel] def elabModel : CommandElab := fun stx => liftTermElabM do
  let spec ← resolveSpec stx[1]
  let env ← getEnv
  if (entries env).any (·.spec == spec) then throwErrorAt stx[1] "vjl_model: {spec} already has a model"
  let model ← Term.withoutErrToSorry do
    let m ← Term.elabTermEnsuringType stx[3] (← inferType (mkConst spec))
    Term.synthesizeSyntheticMVarsNoPostponing
    instantiateMVars m
  if model.hasExprMVar || model.hasLevelMVar then
    throwErrorAt stx[3] "vjl_model: the model has unresolved holes{indentExpr model}"
  if ← reaches env model spec then
    throwErrorAt stx[3] "vjl_model: the model of {spec} refers to it, directly or through other models"
  let cond? := if stx[4].isNone then none else some stx[4][1]
  let stmt ← statement spec model cond?
  let stmtName := spec ++ `Model
  let thmName := spec ++ `model
  Cmd.addDef stmtName (mkSort .zero) stmt
  let (label, hyp) := labelFor env spec
  modifyEnv fun env => modelExt.addEntry env { spec, stmt := stmtName, thm := thmName, label, hyp }
  unless stx[5].isNone do
    let pf ← proveBy stmt stx[5][1]
    Cmd.addThm thmName (mkConst stmtName) pf

structure Eqn where
  entry : Entry
  proof : Expr
  fvar? : Option FVarId := none

def equations (g : MVarId) (ns? : Option Name := none) : MetaM (Array Eqn) := g.withContext do
  let env ← getEnv
  let mut out := #[]
  for e in entries env do
    if let some ns := ns? then
      unless program env e.spec == ns do continue
    if env.contains e.thm then
      out := out.push { entry := e, proof := mkConst e.thm }
      continue
    let stmt ← statementOf e
    for d in ← getLCtx do
      let ty ← instantiateMVars d.type
      if ty == stmt || ty.isConstOf e.stmt then
        out := out.push { entry := e, proof := d.toExpr, fvar? := some d.fvarId }
        break
  return out

def refutation (spec : Name) : Name := spec ++ `f

def lemmas (q : Eqn) : MetaM (Array Expr) := do
  let stmt ← statementOf q.entry
  let spec := q.entry.spec
  let env ← getEnv
  forallTelescope stmt fun xs concl => do
    let concl := concl.consumeMData
    let pf := mkAppN q.proof xs
    let mk (body : Expr) : MetaM Expr := mkLambdaFVars xs body
    unless concl.isAppOfArity ``And 2 do return #[← mk pf]
    let eqn := mkApp3 (mkConst ``And.left) (concl.getArg! 0) (concl.getArg! 1) pf
    let dfn := mkApp3 (mkConst ``And.right) (concl.getArg! 0) (concl.getArg! 1) pf
    let mut out := #[← mk eqn, ← mk (← mkAppM ``eq_true #[dfn])]
    let args := xs.extract 0 (← inferType (mkConst spec)).getForallArity
    let evals := [`eval_Holds, `eval_Refutes, `eval_defined].map (spec ++ ·)
    if env.contains (refutation spec) && evals.all env.contains then
      let ev := evals.toArray.map fun n => mkAppN (mkConst n) args
      out := out.push (← mk (← mkAppM ``refutes_of #[ev[0]!, ev[1]!, ev[2]!, eqn, dfn]))
    return out

def mentions (cs : Array Name) (e : Expr) : Bool := (e.find? fun x => x.isConst && cs.contains x.constName!).isSome

def owned (env : Environment) (spec : Name) : Array Name := #[spec, definedness env spec, refutation spec]

def heads (env : Environment) (qs : Array Eqn) : Array Name := qs.flatMap fun q => owned env q.entry.spec

def hypothesis? (p : Expr) : MetaM (Option Expr) := do
  let head := p.getAppFn
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    let ty ← instantiateMVars d.type
    if ty.consumeMData.getAppFn != head && !(ty.isForall && p.isForall) then continue
    if ← withReducible (isDefEq ty p) then return some d.toExpr
  return none

def allIn? (p : Expr) : Option (Expr × Expr × Expr) :=
  match p.consumeMData with
  | .forallE n α (.forallE _ mem body _) bi =>
    let mem := mem.consumeMData
    if mem.isAppOfArity ``Membership.mem 5 && mem.getArg! 4 == .bvar 0 && !(mem.getArg! 3).hasLooseBVars &&
        !body.hasLooseBVar 0 then
      some (α, mem.getArg! 3, .lam n α (body.lowerLooseBVars 1 1) bi)
    else none
  | _ => none

def unfoldAllIn (α l P : Expr) : MetaM Expr :=
  withLocalDeclD `x α fun x => do
    mkForallFVars #[x] (← mkArrow (← mkAppM ``Membership.mem #[l, x]) (P.beta #[x]))

def arith (p : Expr) : MetaM (Option Expr) := do
  unless ← Stage.arithLike p do return none
  let m ← mkFreshExprSyntheticOpaqueMVar p
  let budget := vjl.modelBudget.get (← getOptions) * 1000
  let closed ← Stage.boundedBy budget do
    try
      let mut g := m.mvarId!
      if p.isAppOfArity ``IntTy.InRange 2 then
        if let .const t _ := (p.getArg! 0).getAppFn then
          if let some lem := Stage.rangeLemma t then
            let [g'] ← g.apply (← mkAppM ``Iff.mpr #[← mkAppOptM lem #[some (p.getArg! 1)]]) | return false
            g := g'
      let focused ← Stage.focusArith g
      Stage.omegaLeaf (← Stage.rangeFacts focused)
      return true
    catch _ => return false
  if closed then return some (← instantiateMVars m) else return none

mutual
partial def discharge (p : Expr) : MetaM (Option Expr) := do
  let p ← instantiateMVars p
  if p.hasExprMVar || p.hasLooseBVars then return none
  let p := p.consumeMData
  if p.isConstOf ``True then return some (mkConst ``True.intro)
  if let some h ← hypothesis? p then return some h
  if p.isAppOfArity ``And 2 then
    let some a ← discharge (p.getArg! 0) | return none
    let some b ← discharge (p.getArg! 1) | return none
    return some (mkApp4 (mkConst ``And.intro) (p.getArg! 0) (p.getArg! 1) a b)
  if let some (α, l, P) := allIn? p then
    let some pf ← each α l P | return none
    return some (← mkExpectedTypeHint pf p)
  if p.isAppOfArity ``IntTy.InRange 2 then
    if let some pf ← VC.holdsByDecide p then return some pf
    let x := (p.getArg! 1).consumeMData
    if x.isAppOfArity ``idx 4 then
      let P := mkApp (mkConst ``IntTy.InRange) (p.getArg! 0)
      if let some h ← each (mkConst ``Int) (x.getArg! 2) P then
        return some (mkApp4 (mkConst ``inRange_idx_of) (p.getArg! 0) (x.getArg! 2) h (x.getArg! 3))
    if x.isAppOfArity ``Nat.cast 3 && x.appArg!.consumeMData.isAppOfArity ``List.length 2 then
      if let some pf ← shorter (p.getArg! 0) (x.appArg!.consumeMData.getArg! 1) then
        return some (← mkExpectedTypeHint pf p)
  arith p

partial def shorter (t L : Expr) : MetaM (Option Expr) := do
  let L ← if L.consumeMData.isAppOf ``Vjl.iset then
      pure (((← unfoldDefinition? L.consumeMData).map (·.headBeta)).getD L)
    else pure L.consumeMData
  let fn := L.getAppFn.constName?.getD .anonymous
  let args := L.getAppArgs
  let step : Option (Expr × MetaM Expr) :=
    if fn == ``Vjl.slice && args.size == 4 then some (args[1]!, mkAppM ``length_slice_le #[args[1]!, args[2]!, args[3]!])
    else if fn == ``List.take && args.size == 3 then some (args[2]!, mkAppM ``length_take_le #[args[1]!, args[2]!])
    else if fn == ``List.drop && args.size == 3 then some (args[2]!, mkAppM ``length_drop_le #[args[1]!, args[2]!])
    else if fn == ``List.set && args.size == 4 then some (args[1]!, mkAppM ``length_set_le #[args[1]!, args[2]!, args[3]!])
    else if fn == ``List.reverse && args.size == 2 then some (args[1]!, mkAppM ``length_reverse_le #[args[1]!])
    else none
  let some (M, le) := step | return none
  let len ← mkAppOptM ``Nat.cast #[mkConst ``Int, none, ← mkAppM ``List.length #[M]]
  let some h ← discharge (mkApp2 (mkConst ``IntTy.InRange) t len) | return none
  return some (← mkAppM ``inRange_length #[h, ← le])

partial def each (α l P : Expr) : MetaM (Option Expr) := do
  if let some h ← hypothesis? (← unfoldAllIn α l P) then return some h
  let l' := l.consumeMData
  let elem (v : Expr) : MetaM (Option Expr) := discharge (P.beta #[v]).headBeta
  let fn := l'.getAppFn.constName?.getD .anonymous
  let args := l'.getAppArgs
  if fn == ``Vjl.slice && args.size == 4 then
    let some h ← each α args[1]! P | return none
    return some (← mkAppM ``AllIn.slice #[h, args[2]!, args[3]!])
  if fn == ``List.take && args.size == 3 then
    let some h ← each α args[2]! P | return none
    return some (← mkAppM ``AllIn.take #[h, args[1]!])
  if fn == ``List.drop && args.size == 3 then
    let some h ← each α args[2]! P | return none
    return some (← mkAppM ``AllIn.drop #[h, args[1]!])
  if fn == ``List.reverse && args.size == 2 then
    let some h ← each α args[1]! P | return none
    return some (← mkAppM ``AllIn.reverse #[h])
  if fn == ``HAppend.hAppend && args.size == 6 then
    let some a ← each α args[4]! P | return none
    let some b ← each α args[5]! P | return none
    return some (← mkAppM ``AllIn.append #[a, b])
  if fn == ``List.cons && args.size == 3 then
    let some a ← elem args[1]! | return none
    let some b ← each α args[2]! P | return none
    return some (← mkAppM ``AllIn.cons #[a, b])
  if fn == ``List.nil then
    return some (← mkAppOptM ``AllIn.nil #[some α, some P])
  if fn == ``Vjl.iset then
    let some l'' ← unfoldDefinition? l' | return none
    return ← each α l''.headBeta P
  if fn == ``List.set && args.size == 4 then
    let some h ← each α args[1]! P | return none
    let some v ← elem args[3]! | return none
    return some (← mkAppM ``AllIn.set #[h, v, args[2]!])
  if fn == ``List.replicate && args.size == 3 then
    let some v ← elem args[2]! | return none
    return some (← mkAppM ``AllIn.replicate #[v, args[1]!])
  return none
end

def simpCtx (qs : Array Eqn) : MetaM Simp.Context := do
  let mut s : SimpTheorems := {}
  for n in [``and_true, ``true_and, ``implies_true, ``true_implies] do
    s ← s.addConst n
  for q in qs do
    for (l, i) in (← lemmas q).zipIdx do
      s ← s.add (.other (Name.mkSimple s!"{q.entry.label}.{i}")) #[] l
  let config : Simp.Config := { failIfUnchanged := false, zeta := false, iota := false, proj := false }
  Simp.mkContext { config with decide := false, arith := false, autoUnfold := false, ground := false } #[s]
    (← getSimpCongrTheorems)

def rewriteWith (ctx : Simp.Context) (e : Expr) : MetaM Simp.Result := do
  let cache : IO.Ref (Std.HashMap Expr (Option Expr)) ← IO.mkRef {}
  let disch : Simp.Discharge := fun p => do
    let key ← instantiateMVars p
    if let some r := (← cache.get)[key]? then return r
    let r ← discharge key
    cache.modify (·.insert key r)
    return r
  let (r, _) ← simp e ctx #[] (some disch)
  return r

def guarded (k : MetaM α) : MetaM (Option α) := do
  let out ← IO.mkRef none
  let s ← saveState
  try
    discard <| Stage.bounded do
      out.set (some (← k))
      return true
  catch _ => s.restore
  out.get

def lastOf (g : MVarId) (fs : Array FVarId) : MetaM (Option FVarId) := g.withContext do
  let mut best := none
  for d in ← getLCtx do
    if fs.contains d.fvarId then best := some d.fvarId
  return best

def replaceHyp (g : MVarId) (d : LocalDecl) (r : Simp.Result) : MetaM MVarId := do
  match r.proof? with
  | none => g.replaceLocalDeclDefEq d.fvarId r.expr
  | some pf =>
    let val ← g.withContext (mkEqMP pf (mkFVar d.fvarId))
    let used := (collectFVars (collectFVars {} r.expr) val).fvarIds
    let some pos ← lastOf g (used.push d.fvarId) | throwError "vjl_model: lost {d.userName}"
    let res ← g.assertAfter pos d.userName r.expr val
    res.mvarId.tryClear d.fvarId

def present (g : MVarId) (ns? : Option Name := none) (hyps : Bool := true) (target : Bool := true) :
    MetaM MVarId := g.withContext do
  if (entries (← getEnv)).isEmpty then return g
  let qs ← equations g ns?
  if qs.isEmpty then return g
  let cs := heads (← getEnv) qs
  let mut todo := #[]
  if hyps then
    for d in (← getLCtx).decls.toArray.filterMap id do
      if d.isImplementationDetail || qs.any (·.fvar? == some d.fvarId) then continue
      if mentions cs (← instantiateMVars d.type) then todo := todo.push d
  let t ← instantiateMVars (← g.getType)
  let rewriteTarget := target && mentions cs t
  if todo.isEmpty && !rewriteTarget then return g
  let some ctx ← guarded (simpCtx qs) | return g
  let mut g := g
  for d in todo.reverse do
    let ty ← instantiateMVars d.type
    unless ← isProp ty do continue
    let some r ← guarded (g.withContext (rewriteWith ctx ty)) | continue
    if r.expr == ty then continue
    if r.expr.consumeMData.isConstOf ``True then
      g ← g.tryClear d.fvarId
      continue
    let some g' ← guarded (replaceHyp g d r) | continue
    g := g'
  if rewriteTarget then
    let some r ← guarded (g.withContext (rewriteWith ctx t)) | return g
    if r.expr != t then
      g ← match r.proof? with
        | some pf => g.replaceTargetEq r.expr pf
        | none => g.replaceTargetDefEq r.expr
  return g

def hide (g : MVarId) (n : Name) (stmt pf : Expr) : MetaM MVarId := g.withContext do
  let tag ← g.getTag
  withLocalDecl n .default stmt (kind := .implDetail) fun h => do
    let g' ← mkFreshExprSyntheticOpaqueMVar (← g.getType) tag
    g.assign (mkApp (← mkLambdaFVars #[h] g') pf)
    return g'.mvarId!

def assume (g : MVarId) (ns : Name) : MetaM (MVarId × Array MVarId) := do
  let env ← getEnv
  let mut g := g
  let mut goals := #[]
  for e in entries env do
    unless program env e.spec == ns do continue
    if env.contains e.thm then continue
    let stmt ← statementOf e
    let m ← g.withContext (mkFreshExprSyntheticOpaqueMVar stmt (Name.mkSimple e.label))
    g ← hide g e.hyp stmt m
    goals := goals.push m.mvarId!
  return (g, goals)

initialize Stage.presenter.set fun hyps target g => present g none hyps target

elab "vjl_models" : tactic => do
  let g ← getMainGoal
  let g' ← present g
  if g' == g then throwError "vjl_models: no modelled spec function occurs in the goal"
  replaceMainGoal [g']

end Vjl.Logic.Model
