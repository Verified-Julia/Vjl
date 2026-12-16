/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Lean

open Lean

namespace VjlExport

structure State where
  names : Std.HashMap Name Nat := (∅ : Std.HashMap Name Nat).insert .anonymous 0
  levels : Std.HashMap Level Nat := {}
  exprs : Std.HashMap Expr Nat := {}
  blocks : NameSet := {}

abbrev M := ReaderT IO.FS.Handle (StateRefT State IO)

def emit (line : String) : M Unit := do (← read).putStrLn line

def hexDigit (n : Nat) : Char := if n < 10 then Char.ofNat (48 + n) else Char.ofNat (87 + n)

def hex (s : String) : String :=
  s.toUTF8.foldl (fun acc b => (acc.push (hexDigit (b.toNat / 16))).push (hexDigit (b.toNat % 16))) "x"

partial def name (n : Name) : M Nat := do
  if let some i := (← get).names[n]? then return i
  match n with
  | .anonymous => pure ()
  | .str p s => emit s!"N S {← name p} {hex s}"
  | .num p k => emit s!"N I {← name p} {k}"
  let i := (← get).names.size
  modify fun s => { s with names := s.names.insert n i }
  return i

partial def level (l : Level) : M Nat := do
  if let some i := (← get).levels[l]? then return i
  match l with
  | .zero => emit "L Z"
  | .succ a => emit s!"L S {← level a}"
  | .max a b => emit s!"L M {← level a} {← level b}"
  | .imax a b => emit s!"L X {← level a} {← level b}"
  | .param n => emit s!"L P {← name n}"
  | .mvar _ => throw (IO.userError "a universe metavariable in the proof")
  let i := (← get).levels.size
  modify fun s => { s with levels := s.levels.insert l i }
  return i

partial def expr (e : Expr) : M Nat := do
  if let .mdata _ b := e then return ← expr b
  if let some i := (← get).exprs[e]? then return i
  match e with
  | .bvar i => emit s!"E V {i}"
  | .sort l => emit s!"E S {← level l}"
  | .const n ls =>
    let n ← name n
    let ls ← ls.mapM level
    emit s!"E C {n} {" ".intercalate (ls.map toString)}"
  | .app f a => emit s!"E A {← expr f} {← expr a}"
  | .lam n t b _ => emit s!"E L {← name n} {← expr t} {← expr b}"
  | .forallE n t b _ => emit s!"E P {← name n} {← expr t} {← expr b}"
  | .letE n t v b _ => emit s!"E Z {← name n} {← expr t} {← expr v} {← expr b}"
  | .lit (.natVal k) => emit s!"E N {k}"
  | .lit (.strVal s) => emit s!"E T {hex s}"
  | .proj n i b => emit s!"E J {← name n} {i} {← expr b}"
  | _ => throw (IO.userError "a free variable or metavariable in the proof")
  let i := (← get).exprs.size
  modify fun s => { s with exprs := s.exprs.insert e i }
  return i

def params (ps : List Name) : M String := do
  let ps ← ps.mapM name
  return " ".intercalate ((toString ps.length) :: ps.map toString)

def constant (cs : Std.HashMap Name ConstantInfo) (ci : ConstantInfo) : M Unit := do
  if ci.isUnsafe || ci.isPartial then return
  match ci with
  | .axiomInfo v => emit s!"D A {← name v.name} {← params v.levelParams} {← expr v.type}"
  | .defnInfo v =>
    let h := match v.hints with
      | .opaque => "O"
      | .abbrev => "A"
      | .regular k => s!"R{k}"
    emit s!"D D {← name v.name} {h} {← params v.levelParams} {← expr v.type} {← expr v.value}"
  | .thmInfo v => emit s!"D T {← name v.name} {← params v.levelParams} {← expr v.type} {← expr v.value}"
  | .opaqueInfo v => emit s!"D O {← name v.name} {← params v.levelParams} {← expr v.type} {← expr v.value}"
  | .quotInfo _ => emit "D Q"
  | .ctorInfo v => emit s!"O {← name v.name} {← name v.induct}"
  | .recInfo v => if let i :: _ := v.all then emit s!"O {← name v.name} {← name i}"
  | .inductInfo v =>
    if (← get).blocks.contains v.name then return
    modify fun s => { s with blocks := v.all.foldl (·.insert ·) s.blocks }
    let mut line := s!"D I {v.numParams} {← params v.levelParams} {v.all.length}"
    for i in v.all do
      let some (.inductInfo w) := cs[i]? | throw (IO.userError s!"incomplete inductive block {i}")
      line := line ++ s!" {← name i} {← expr w.type} {w.ctors.length}"
      for c in w.ctors do
        let some ci := cs[c]? | throw (IO.userError s!"missing constructor {c}")
        line := line ++ s!" {← name c} {← expr ci.type}"
    emit line

def same (a b : ConstantInfo) : Bool :=
  match a, b with
  | .thmInfo x, .thmInfo y => x.levelParams == y.levelParams && x.type == y.type
  | .defnInfo x, .defnInfo y => x.levelParams == y.levelParams && x.type == y.type && x.value == y.value
  | _, _ => false

def run (olean out : System.FilePath) (helpers : List String) : IO Unit := do
  let h ← IO.FS.Handle.mk out .write
  let localNames := helpers.map String.toName
  let dir := olean.parent.getD "."
  let files := helpers.map fun n => dir / ((n.replace "." "/") ++ ".olean")
  let mut mods := #[]
  let mut external : Array Import := #[]
  for file in files ++ [olean] do
    let (mod, _) ← readModuleData file
    mods := mods.push mod
    for imp in mod.imports do
      unless localNames.contains imp.module || external.any (·.module == imp.module) do
        external := external.push { module := imp.module }
  initSearchPath (← findSysroot)
  let env ← importModules external {} (trustLevel := 0)
  let go : M Unit := do
    let mut imports : NameSet := {}
    for mod in mods do
      for imp in mod.imports do
        unless localNames.contains imp.module || imports.contains imp.module do
          emit s!"M {← name imp.module}"
          imports := imports.insert imp.module
      let mut cs : Std.HashMap Name ConstantInfo := {}
      for n in mod.constNames, c in mod.constants do cs := cs.insert n c
      for c in mod.constants do
        if let some ci := env.find? c.name then
          if same ci c then continue
        constant cs c
  (go.run h).run' {}
  h.flush

end VjlExport

namespace VjlElaborate

open Lean Elab

structure Imports where
  modules : Std.HashMap Name NonScalar
  order : Array Name

unsafe def restrict (s : ImportState) (order : Array Name) : ImportState :=
  let keep := order.foldl NameSet.insert {}
  let all : Imports := unsafeCast s
  unsafeCast ({ modules := all.modules.filter fun n _ => keep.contains n, order } : Imports)

partial def closure (deps : Std.HashMap Name (Array Import)) (imports : Array Import) (seen : NameSet × Array Name) :
    NameSet × Array Name :=
  imports.foldl (init := seen) fun (visited, order) i =>
    if visited.contains i.module then (visited, order) else
      let (visited, order) := closure deps (deps.getD i.module #[]) (visited, order)
      if visited.contains i.module then (visited, order) else (visited.insert i.module, order.push i.module)

unsafe def importing (act : IO α) : IO α := do
  enableInitializersExecution
  withImporting act

partial def finalState (snap : Language.Lean.CommandParsedSnapshot) : Command.State :=
  match snap.nextCmdSnap? with
  | some next => finalState next.get
  | none => snap.elabSnap.resultSnap.get.cmdState

structure Module where
  name : Name
  input : Parser.InputContext
  state : Parser.ModuleParserState
  messages : MessageLog
  imports : Array Import

def render (msgs : List Message) : IO (String × Bool) := do
  let mut out := ""
  for m in msgs do
    let text ← m.toString
    out := out ++ if m.severity matches .information then mkErrorStringWithPos m.fileName m.pos text (kind := "info") else text
  return (out, msgs.any (·.severity matches .error))

def framed (msgs : List Message) : IO (String × Bool) := do
  let mut out := ""
  for m in msgs do out := out ++ (← render [m]).1 ++ "\x00\n"
  return (out, msgs.any (·.severity matches .error))

def within (n : Name) (act : IO α) : IO α :=
  try act catch e => throw (IO.userError s!"{n}: {e}")

partial def report (t : Language.SnapshotTree) : IO Bool := do
  let (text, bad) ← framed t.element.diagnostics.msgLog.toList
  unless text.isEmpty do
    IO.print text
    (← IO.getStdout).flush
  t.children.foldlM (init := bad) fun failed c => return (← report (← IO.wait c.task)) || failed

def elaborate (m : Module) (env : Environment) (opts : Options) (out : System.FilePath) (incremental : Bool) :
    IO (String × Bool) := do
  let snap := (← Language.Lean.processCommands m.input m.state (Command.mkState (env.setMainModule m.name) {} opts)).get
  let tree := Language.toSnapshotTree snap
  let (text, failed) ← if incremental then do
      let bad ← report tree
      pure ("", bad)
    else render (tree.getAll.toList.flatMap (·.diagnostics.msgLog.toList))
  unless failed do
    writeModule (finalState snap).env out
  return (text, failed)

unsafe def run (dynlibs : List String) (skipKernel incremental : Bool) (sources objects : System.FilePath) (names : List Name) :
    IO Bool := do
  for d in dynlibs do loadDynlib d
  let opts : Options := {}
  let opts := Elab.async.set opts true
  let opts := internal.cmdlineSnapshots.set opts !incremental
  let opts := if skipKernel then debug.skipKernelTC.set opts true else opts
  let file (root : System.FilePath) (n : Name) (ext : String) :=
    System.mkFilePath (root.toString :: n.components.map Name.toString) |>.addExtension ext
  let mut modules : Array Module := #[]
  let mut external : Array Import := #[]
  let mut failed := false
  for n in names do
    let path := file sources n "lean"
    let input := Parser.mkInputContext (← IO.FS.readFile path) path.toString
    let (header, state, messages) ← Parser.parseHeader input
    let imports := headerToImports header
    for i in imports do
      unless names.contains i.module || external.contains i do
        external := external.push i
    modules := modules.push { name := n, input, state, messages, imports }
  initSearchPath (← findSysroot)
  let (_, loaded) ← importing (importModulesCore external).run
  let base ← importing (finalizeImport loaded external opts (leakEnv := true) (loadExts := true))
  enableInitializersExecution
  let mut deps : Std.HashMap Name (Array Import) := {}
  for n in base.header.moduleNames, d in base.header.moduleData do deps := deps.insert n d.imports
  let baseOrder := (closure deps external ({}, #[])).2
  for m in modules do deps := deps.insert m.name m.imports
  let mut loaded := loaded
  let mut done : NameSet := {}
  let mut waiting := modules.toList
  let mut running : List (Task (Except IO.Error (Name × String × Bool))) := []
  repeat
    let (ready, blocked) := waiting.partition fun m =>
      m.imports.all fun i => !names.contains i.module || done.contains i.module
    waiting := blocked
    for m in ready do
      let (text, bad) ← (if incremental then framed else render) m.messages.toList
      if bad then
        IO.print text
        failed := true
        continue
      let locals := m.imports.filter (names.contains ·.module)
      let (_, s) ← within m.name ((importModulesCore locals).run loaded)
      loaded := s
      let order := (closure deps m.imports ({}, #[])).2
      let state := restrict loaded order
      let out := file objects m.name "olean"
      if incremental then
        IO.print text
        (← IO.getStdout).flush
      let task ← IO.asTask (prio := .dedicated) <| within m.name do
        let env ← if order == baseOrder && m.imports == external then pure base else
          finalizeImport state m.imports opts (leakEnv := true) (loadExts := true)
        let (more, bad) ← elaborate m env opts out incremental
        return (m.name, (if incremental then "" else text) ++ more, bad)
      running := task :: running
    match h : running with
    | [] => break
    | _ :: _ =>
      let (result, rest) ← IO.waitAny' running (by simp [h])
      running := rest
      let (n, text, bad) ← IO.ofExcept result
      IO.print text
      (← IO.getStdout).flush
      if bad then failed := true else done := done.insert n
  return !failed && waiting.isEmpty

end VjlElaborate

def main (args : List String) : IO UInt32 := do
  try
    match args with
    | ["--imports", file] =>
      let header ← Lean.parseImports' (← IO.FS.readFile file) file
      for imp in header.imports do IO.println imp.module
    | "--elaborate" :: rest =>
      let (flags, rest) := rest.span (·.startsWith "-")
      unless flags.all (fun f => f == "--skip-kernel" || f == "--incremental" || f.startsWith "--load-dynlib=") do
        IO.eprintln s!"unknown flag in {flags}"; return 2
      let dynlibs := flags.filterMap fun f => (f.dropPrefix? "--load-dynlib=").map (·.toString)
      let sources :: objects :: names@(_ :: _) := rest
        | IO.eprintln "usage: vjl-export --elaborate [--load-dynlib=LIB] [--skip-kernel] [--incremental] SOURCES OBJECTS MODULE ..."; return 2
      unless ← unsafe VjlElaborate.run dynlibs (flags.contains "--skip-kernel") (flags.contains "--incremental") sources objects
          (names.map String.toName) do
        return 1
    | olean :: out :: helpers => VjlExport.run olean out helpers
    | _ => IO.eprintln "usage: vjl-export PROOF.olean OUT [MODULE ...] | --imports FILE | --elaborate [FLAGS] SOURCES OBJECTS MODULE ..."; return 2
    return 0
  catch e =>
    IO.eprintln s!"error: {e}"
    IO.Process.exit 1
