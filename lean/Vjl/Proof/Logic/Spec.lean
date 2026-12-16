/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Return

namespace Vjl.Logic

structure Sig where
  params : List Ty
  names : List String
  ret : Ty
  mods : List Nat := []
  fresh : Bool := false
  nglob : Nat := 0
  apart : List (Nat × Nat) := []
  nest : List (Nat × List Nat) := []
  retNames : List String := []

def Sig.shape (σ : Sig) : ReturnShape σ.ret := Ty.namedShape σ.retNames σ.ret

def appendL {α : Type u} : List α → List α → List α
  | [], ys => ys
  | x :: xs, ys => x :: appendL xs ys

def grefsFrom (k : Nat) : Nat → List Value
  | 0 => []
  | n + 1 => .ref k :: grefsFrom (k + 1) n

def nthV : List Value → Nat → Value
  | [], _ => .nothing
  | v :: _, 0 => v
  | _ :: vs, n + 1 => nthV vs n

def valueAt : Value → List Nat → Value
  | v, [] => v
  | .tuple ws, k :: p => valueAt (nthV ws k) p
  | .struct _ ws, k :: p => valueAt (nthV ws k) p
  | _, _ :: _ => .nothing

def nestArgs : List (Nat × List Nat) → List Value → List Value
  | [], _ => []
  | (r, p) :: ns, args => valueAt (nthV args r) p :: nestArgs ns args

namespace Sig

def full (σ : Sig) (args : List Value) : List Value :=
  match σ.nglob, σ.nest with
  | 0, [] => args
  | n, ns => appendL args (appendL (nestArgs ns args) (grefsFrom 0 n))

def gbase (σ : Sig) : Nat := Nat.sub (len σ.params) σ.nglob

def nreal (σ : Sig) : Nat := Nat.sub σ.gbase (len σ.nest)

def modTys (σ : Sig) : List Ty := map (fun i => getD σ.params i .nothing) σ.mods

def modNames (σ : Sig) : List String := map (fun i => getD σ.names i "x") σ.mods

def modRefs (σ : Sig) (args : List Value) : List Nat :=
  σ.mods.filterMap fun i => match (args[i]? : Option Value) with
    | some (.ref r) => some r
    | _ => none

def Agree (σ : Sig) (xs₀ : Ty.Ms σ.params) (cur : Ty.Ms σ.modTys) (xs : Ty.Ms σ.params) : Prop :=
  (∀ i, i ∉ σ.mods → Ty.Ms.nth σ.params xs i = Ty.Ms.nth σ.params xs₀ i) ∧
  ∀ j i, σ.mods[j]? = some i → Ty.Ms.nth σ.params xs i = Ty.Ms.nth σ.modTys cur j

end Sig

inductive Live where
  | param (i : Nat)
  | val (t : Ty)
  | fresh (t : Ty)

namespace Live

def tys : List (Nat × String × Live) → List Ty
  | [] => []
  | (_, _, .param _) :: rest => tys rest
  | (_, _, .val t) :: rest => t :: tys rest
  | (_, _, .fresh t) :: rest => t :: tys rest

def names : List (Nat × String × Live) → List String
  | [] => []
  | (_, _, .param _) :: rest => names rest
  | (_, n, .val _) :: rest => n :: names rest
  | (_, n, .fresh _) :: rest => n :: names rest

def Holds (h₀ h : Heap) (args : List Value) (env : Env) :
    (live : List (Nat × String × Live)) → Ty.Ms (tys live) → Prop
  | [], _ => True
  | (slot, _, .param i) :: rest, ys => env.get slot = args[i]? ∧ Holds h₀ h args env rest ys
  | (slot, _, .val t) :: rest, (y, ys) =>
    (∃ w, env.get slot = some w ∧ t.Holds h w y) ∧ Holds h₀ h args env rest ys
  | (slot, _, .fresh t) :: rest, (y, ys) =>
    (∃ r, env.get slot = some (.ref r) ∧ h₀.length ≤ r ∧ t.Holds h (.ref r) y) ∧
      Holds h₀ h args env rest ys

end Live

structure TCut (σ : Sig) where
  name : String
  nvars : Nat
  live : List (Nat × String × Live)
  inv : Ty.Ms σ.params → Ty.Ms σ.modTys → Ty.Ms (Live.tys live) → Prop
  measure : Ty.Ms σ.params → Ty.Ms σ.modTys → Ty.Ms (Live.tys live) → Measure := fun _ _ _ => []
  handlers : List Nat := []
  apart : List (Nat × Nat) := []
  entry : List String := []
  frame : Ty.Ms σ.params → Ty.Ms σ.modTys → Ty.Ms (Live.tys live) → Prop := fun _ _ _ => True

def namesOr : List String → List String → List String
  | [], ns => ns
  | ns, _ => ns

structure TSpec where
  name : String
  sig : Sig
  pre : Ty.Ms sig.params → Prop
  post : Ty.Ms sig.params → Ty.Ms sig.params → sig.ret.M → Prop
  variant : Ty.Ms sig.params → Measure := fun _ => []
  cuts : List (Nat × TCut sig) := []

structure TAnnot where
  specs : List (Option TSpec)
  libs : List TSpec := []
  ranks : List Nat
  fuel : Nat
  wraps : List Nat := []

def RefOut (h : Heap) (r q : Nat) : Prop := ∀ (refs : List Nat) (element : Ty), h[q]? = some (.vec (refs.map Value.ref) element) → r ∉ refs

def RefsApart (arg : Nat → Option Value) (h : Heap) (ps : List (Nat × Nat)) : Prop :=
  ∀ a b, (a, b) ∈ ps → ∀ ra rb, arg a = some (.ref ra) → arg b = some (.ref rb) →
    rb ≠ ra ∧ RefOut h rb ra

abbrev EnvApart (env : Env) := RefsApart env.get

def requireApart (ps : List (Nat × Nat)) (apart pre : Prop) : Prop :=
  match ps with
  | [] => pre
  | _ :: _ => apart ∧ pre

def TSpec.rawSpec (s : TSpec) : FnSpec where
  pre args h := ∃ xs, Ty.HoldsAll h s.sig.params args xs ∧
    requireApart s.sig.apart (RefsApart (fun i => args[i]?) h s.sig.apart) (s.pre xs)
  post args h₀ res h := ∃ xs₀ xs r,
    Ty.HoldsAll h₀ s.sig.params args xs₀ ∧ Ty.HoldsAll h s.sig.params args xs ∧
    s.sig.shape.Holds h res r ∧ (s.sig.fresh = true → s.sig.shape.Fresh h₀.length res) ∧
    Frame h₀ h (s.sig.modRefs args) ∧ s.post xs₀ xs r
  variant args h m := ∃ xs, Ty.HoldsAll h s.sig.params args xs ∧ m = s.variant xs

def TSpec.toFnSpec (s : TSpec) : FnSpec where
  pre args h := s.rawSpec.pre (s.sig.full args) h
  post args h₀ res h := s.rawSpec.post (s.sig.full args) h₀ res h
  variant args h m := s.rawSpec.variant (s.sig.full args) h m

def Sig.Keep (σ : Sig) (h₀ h : Heap) (args : List Value) : Prop :=
  ∀ i e r, i ∉ σ.mods → getD σ.params i .nothing = .vecvec e → args[i]? = some (.ref r) → h[r]? = h₀[r]?

def TCut.State {σ : Sig} (c : TCut σ) (args : List Value) (h₀ : Heap) (env : Env) (h : Heap)
    (xs₀ : Ty.Ms σ.params) (cur : Ty.Ms σ.modTys) (ys : Ty.Ms (Live.tys c.live)) : Prop :=
  Ty.HoldsAll h₀ σ.params args xs₀ ∧
  (∃ xs, Ty.HoldsAll h σ.params args xs ∧ σ.Agree xs₀ cur xs) ∧
  Live.Holds h₀ h args env c.live ys ∧ c.nvars ≤ env.length ∧ h₀.length ≤ h.length ∧
  Frame h₀ h (σ.modRefs args) ∧ σ.Keep h₀ h args

def TCut.toCut {σ : Sig} (c : TCut σ) : Cut where
  inv args h₀ env h := ∃ xs₀ cur ys, c.State (σ.full args) h₀ env h xs₀ cur ys ∧ c.inv xs₀ cur ys ∧
    c.frame xs₀ cur ys ∧ EnvApart env h c.apart
  measure args h₀ env h m := ∃ xs₀ cur ys, c.State (σ.full args) h₀ env h xs₀ cur ys ∧
    m = c.measure xs₀ cur ys
  handlers := c.handlers

def TAnnot.toAnnot (A : TAnnot) : Annot where
  specs := A.specs.map fun o => o.map TSpec.toFnSpec
  cuts := A.specs.map fun o => match o with
    | some s => s.cuts.map fun pc => (pc.1, pc.2.toCut)
    | none => []
  ranks := A.ranks
  fuel := A.fuel

def TAnnot.spec (A : TAnnot) (f : Nat) : Option TSpec := (A.specs[f]?).join

def ExtSpec (p : External) (s : FnSpec) : Prop :=
  ∀ args h, s.pre args h → ∃ v h', p args h = .ok v h' ∧ s.post args h v h'

def ExtsOk (libs : List TSpec) (ext : List External) : Prop :=
  ∀ k s, libs[k]? = some s → ExtSpec (ext.getD k (fun _ _ => .unsupported)) s.toFnSpec

def LibsOk (libs : List TSpec) (ext : List Library) : Prop :=
  ∀ o, ExtsOk libs (ext.map fun e => e o)

end Vjl.Logic
