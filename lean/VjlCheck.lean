/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean

open Lean

namespace VjlCheck

def allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

def plainName : Name → Bool
  | .anonymous => true
  | .str p s => plainName p && !s.isEmpty && s.all fun c => c.isAlphanum || c == '_'
  | .num _ _ => false

def allowedImport (program : Name) (library : NameSet) (m : Name) : Bool :=
  plainName m && (m == program || library.contains m || [`Init, `Std, `Lean, `Mathlib, `Batteries, `Aesop, `Qq, `Plausible,
    `ProofWidgets, `LeanSearchClient, `ImportGraph].any (·.isPrefixOf m))

structure Proof where
  names : Array Name := #[.anonymous]
  levels : Array Level := #[]
  exprs : Array Expr := #[]
  imports : Array Name := #[]
  order : Array Name := #[]
  decls : Std.HashMap Name Declaration := {}
  owner : Std.HashMap Name Name := {}

abbrev ParseM := StateT Proof (Except String)

def nat (t : String) : ParseM Nat :=
  match t.toNat? with
  | some n => pure n
  | none => throw s!"`{t}` is not a number"

def nameAt (t : String) : ParseM Name := do
  match (← get).names[← nat t]? with
  | some n => pure n
  | none => throw s!"no name {t}"

def levelAt (t : String) : ParseM Level := do
  match (← get).levels[← nat t]? with
  | some l => pure l
  | none => throw s!"no level {t}"

def exprAt (t : String) : ParseM Expr := do
  match (← get).exprs[← nat t]? with
  | some e => pure e
  | none => throw s!"no term {t}"

def hexValue (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - 48)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 87)
  else none

def text (t : String) : ParseM String := do
  let rec go : List Char → ByteArray → Option ByteArray
    | [], acc => some acc
    | a :: b :: rest, acc =>
      match hexValue a, hexValue b with
      | some x, some y => go rest (acc.push (UInt8.ofNat (16 * x + y)))
      | _, _ => none
    | _, _ => none
  match t.toList with
  | 'x' :: cs =>
    match (go cs ByteArray.empty).bind String.fromUTF8? with
    | some s => pure s
    | none => throw s!"`{t}` is not a string"
  | _ => throw s!"`{t}` is not a string"

def take (n : Nat) (ts : List String) : ParseM (List String × List String) :=
  if n ≤ ts.length then pure (ts.take n, ts.drop n) else throw "a line is too short"

def params (ts : List String) : ParseM (List Name × List String) := do
  let k :: ts := ts | throw "a line is too short"
  let (ps, ts) ← take (← nat k) ts
  return (← ps.mapM nameAt, ts)

def declare (ns : List Name) (d : Declaration) : ParseM Unit :=
  modify fun s => { s with
    order := s.order ++ ns.toArray
    decls := ns.foldl (fun m n => m.insert n d) s.decls }

def inductiveTypes : Nat → List String → ParseM (List InductiveType)
  | 0, [] => pure []
  | 0, _ => throw "a line is too long"
  | k + 1, n :: t :: c :: ts => do
    let (cs, ts) ← take (2 * (← nat c)) ts
    let rec ctors : List String → ParseM (List Constructor)
      | cn :: ct :: rest => do
        return { name := ← nameAt cn, type := ← exprAt ct } :: (← ctors rest)
      | _ => pure []
    let ty : InductiveType := { name := ← nameAt n, type := ← exprAt t, ctors := ← ctors cs }
    return ty :: (← inductiveTypes k ts)
  | _, _ => throw "a line is too short"

def line (l : String) : ParseM Unit := do
  let pushExpr (e : Expr) : ParseM Unit := modify fun s => { s with exprs := s.exprs.push e }
  let pushLevel (v : Level) : ParseM Unit := modify fun s => { s with levels := s.levels.push v }
  let pushName (n : Name) : ParseM Unit := modify fun s => { s with names := s.names.push n }
  match l.splitOn " " |>.filter (· ≠ "") with
  | ["M", n] => do
    let n ← nameAt n
    modify fun s => { s with imports := s.imports.push n }
  | ["N", "S", p, s] => do pushName (.str (← nameAt p) (← text s))
  | ["N", "I", p, k] => do pushName (.num (← nameAt p) (← nat k))
  | ["L", "Z"] => pushLevel .zero
  | ["L", "S", a] => do pushLevel (.succ (← levelAt a))
  | ["L", "M", a, b] => do pushLevel (.max (← levelAt a) (← levelAt b))
  | ["L", "X", a, b] => do pushLevel (.imax (← levelAt a) (← levelAt b))
  | ["L", "P", n] => do pushLevel (.param (← nameAt n))
  | ["E", "V", i] => do pushExpr (.bvar (← nat i))
  | ["E", "S", a] => do pushExpr (.sort (← levelAt a))
  | "E" :: "C" :: n :: ls => do pushExpr (.const (← nameAt n) (← ls.mapM levelAt))
  | ["E", "A", f, a] => do pushExpr (.app (← exprAt f) (← exprAt a))
  | ["E", "L", n, t, b] => do pushExpr (.lam (← nameAt n) (← exprAt t) (← exprAt b) .default)
  | ["E", "P", n, t, b] => do pushExpr (.forallE (← nameAt n) (← exprAt t) (← exprAt b) .default)
  | ["E", "Z", n, t, v, b] => do
    pushExpr (.letE (← nameAt n) (← exprAt t) (← exprAt v) (← exprAt b) false)
  | ["E", "N", k] => do pushExpr (.lit (.natVal (← nat k)))
  | ["E", "T", s] => do pushExpr (.lit (.strVal (← text s)))
  | ["E", "J", n, i, b] => do pushExpr (.proj (← nameAt n) (← nat i) (← exprAt b))
  | ["O", n, o] => do
    let n ← nameAt n
    let o ← nameAt o
    modify fun s => { s with order := s.order.push n, owner := s.owner.insert n o }
  | ["D", "Q"] => declare [``Quot] .quotDecl
  | "D" :: "A" :: n :: ts => do
    let n ← nameAt n
    let (ps, ts) ← params ts
    let [t] := ts | throw "a malformed axiom"
    declare [n] (.axiomDecl { name := n, levelParams := ps, type := ← exprAt t, isUnsafe := false })
  | "D" :: "D" :: n :: h :: ts => do
    let n ← nameAt n
    let hints ← match h.toList with
      | ['O'] => pure ReducibilityHints.opaque
      | ['A'] => pure ReducibilityHints.abbrev
      | 'R' :: k => do
        let k ← nat (String.ofList k)
        if k < UInt32.size then pure (ReducibilityHints.regular k.toUInt32) else throw "a malformed hint"
      | _ => throw "a malformed hint"
    let (ps, ts) ← params ts
    let [t, v] := ts | throw "a malformed definition"
    let type ← exprAt t
    let value ← exprAt v
    declare [n] (.defnDecl { name := n, levelParams := ps, type := type, value := value, hints := hints, safety := .safe, all := [n] })
  | "D" :: "T" :: n :: ts => do
    let n ← nameAt n
    let (ps, ts) ← params ts
    let [t, v] := ts | throw "a malformed theorem"
    let type ← exprAt t
    let value ← exprAt v
    declare [n] (.thmDecl { name := n, levelParams := ps, type := type, value := value, all := [n] })
  | "D" :: "O" :: n :: ts => do
    let n ← nameAt n
    let (ps, ts) ← params ts
    let [t, v] := ts | throw "a malformed opaque definition"
    let type ← exprAt t
    let value ← exprAt v
    declare [n] (.opaqueDecl { name := n, levelParams := ps, type := type, value := value, isUnsafe := false, all := [n] })
  | "D" :: "I" :: np :: ts => do
    let (ps, ts) ← params ts
    let k :: ts := ts | throw "a malformed inductive type"
    let types ← inductiveTypes (← nat k) ts
    declare (types.map (·.name)) (.inductDecl ps (← nat np) types false)
  | [] => pure ()
  | _ => throw s!"a malformed line: {l.take 40}"

partial def parse (h : IO.FS.Handle) (p : Proof) : IO (Except String Proof) := do
  let l ← h.getLine
  if l.isEmpty then return .ok p
  unless l.toUTF8.data.all (· < 128) do return .error "a line is not ASCII"
  match (line (l.replace "\n" "")).run p with
  | .ok ((), p) => parse h p
  | .error e => return .error e

def usedConstants : Declaration → NameSet
  | .axiomDecl v => v.type.getUsedConstantsAsSet
  | .defnDecl v => v.type.getUsedConstantsAsSet.union v.value.getUsedConstantsAsSet
  | .thmDecl v => v.type.getUsedConstantsAsSet.union v.value.getUsedConstantsAsSet
  | .opaqueDecl v => v.type.getUsedConstantsAsSet.union v.value.getUsedConstantsAsSet
  | .quotDecl => ({} : NameSet).insert ``Eq
  | .inductDecl _ _ types _ => types.foldl (fun s t =>
      t.ctors.foldl (fun s c => s.union c.type.getUsedConstantsAsSet)
        (s.union t.type.getUsedConstantsAsSet)) {}
  | .mutualDefnDecl _ => {}

partial def axiomsOf (env : Kernel.Environment) (root : Name) : Except String NameSet := do
  let rec visit (name : Name) (seen : NameSet × NameSet) : Except String (NameSet × NameSet) := do
    let (visited, found) := seen
    if visited.contains name then return seen
    let visited := visited.insert name
    let some info := env.find? name | throw s!"unknown constant {name}"
    let found := if info matches .axiomInfo _ then found.insert name else found
    let mut acc := (visited, found)
    let deps := info.type.getUsedConstants ++
      (match info.value? (allowOpaque := true) with
       | some v => v.getUsedConstants
       | none => #[])
    for d in deps do
      acc ← visit d acc
    match info with
    | .inductInfo v => for c in v.ctors do acc ← visit c acc
    | _ => pure ()
    return acc
  return (← visit root ({}, {})).2

structure Replay where
  env : Kernel.Environment
  seen : NameSet := {}
  theorems : Array (Kernel.Environment × TheoremVal) := #[]

abbrev ReplayM := StateRefT Replay (ExceptT String IO)

def kernelAdd (d : Declaration) : ReplayM Unit := do
  match (← get).env.addDeclCore 0 0 d none with
  | .ok env => modify fun s => { s with env }
  | .error ex => throw (← (ex.toMessageData {}).toString)

partial def replayConst (p : Proof) (n : Name) : ReplayM Unit := do
  if (← get).seen.contains n then return
  modify fun s => { s with seen := s.seen.insert n }
  if let some o := p.owner[n]? then
    replayConst p o
    return
  let some d := p.decls[n]? | return
  if let .inductDecl _ _ types _ := d then
    for t in types do modify fun s => { s with seen := s.seen.insert t.name }
  for c in usedConstants d do replayConst p c
  match d with
  | .thmDecl v =>
    modify fun s => { s with theorems := s.theorems.push (s.env, v) }
    match (← get).env.addDeclWithoutChecking d with
    | .ok env => modify fun s => { s with env }
    | .error ex => throw (← (ex.toMessageData {}).toString)
  | d => kernelAdd d

def replay (env : Environment) (p : Proof) : IO (Except String Kernel.Environment) := do
  let run : ReplayM Unit := for n in p.order do replayConst p n
  match ← (run.run { env := env.toKernelEnv }).run with
  | .error e => return .error e
  | .ok ((), s) =>
    let tasks := s.theorems.map fun (e, v) =>
      (v.name, Task.spawn fun _ => e.addDeclCore 0 0 (.thmDecl v) none)
    for (n, t) in tasks do
      if let .error ex := t.get then
        return .error s!"{n}: {← (ex.toMessageData {}).toString}"
    return .ok s.env

def check (file : System.FilePath) (name : Name) (library : NameSet) : IO (Except String Unit) := do
  let program := `Gen ++ name
  let p ← match ← parse (← IO.FS.Handle.mk file .read) {} with
    | .ok p => pure p
    | .error e => return .error s!"the exported proof is malformed: {e}"
  for m in p.imports do
    unless allowedImport program library m do
      return .error s!"the proof imports {m}"
  unless p.imports.contains program do
    return .error s!"the proof does not import {program}"
  let env ← importModules (p.imports.map fun m => { module := m }) {} (trustLevel := 0)
  let claims := name ++ `Claims
  let verified := name ++ `verified
  unless env.contains claims do
    return .error s!"{claims} is not defined"
  match env.getModuleIdxFor? claims, env.getModuleIdx? program with
  | some i, some j =>
    unless i.toNat == j.toNat do
      return .error s!"{claims} is not defined by {program}"
  | _, _ => return .error s!"{claims} is not defined by {program}"
  for n in p.order do
    if env.contains n then
      return .error s!"the proof redeclares {n}"
  let env ← match ← replay env p with
    | .ok env => pure env
    | .error e => return .error s!"the kernel rejected the proof: {e}"
  unless p.decls.contains verified do
    return .error s!"the proof does not define {verified}"
  let some info := env.find? verified | return .error s!"{verified} is missing"
  unless info matches .thmInfo _ do
    return .error s!"{verified} is not a theorem"
  unless info.levelParams.isEmpty && info.type == mkConst claims do
    return .error s!"{verified} does not state {claims}"
  match axiomsOf env verified with
  | .error e => return .error e
  | .ok axioms =>
    for a in axioms.toList do
      unless allowedAxioms.contains a do
        return .error s!"the proof depends on the axiom {a}"
  return .ok ()

end VjlCheck

def main (args : List String) : IO UInt32 := do
  let [file, name, modules] := args
    | IO.eprintln "usage: vjl-check PROOF.export NAME LIBRARY-MODULES"; return 2
  try
    let sysroot ← match ← IO.getEnv "LEAN_SYSROOT" with
      | some dir => pure (System.FilePath.mk dir)
      | none => findSysroot
    initSearchPath sysroot
    let lines := (← IO.FS.readFile modules).splitOn "\n"
    let library := lines.foldl (init := ({} : NameSet)) fun ns l =>
      if (`Vjl).isPrefixOf l.toName then ns.insert l.toName else ns
    match ← VjlCheck.check file name.toName library with
    | .ok () => IO.println "verified"; return 0
    | .error e => IO.println s!"rejected: {e}"; return 1
  catch e =>
    IO.eprintln s!"error: {e}"
    return 2
