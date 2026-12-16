/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Spec

namespace Vjl

structure Cut where
  inv : List Value → Heap → Env → Heap → Prop
  measure : List Value → Heap → Env → Heap → Measure → Prop := fun _ _ _ _ m => m = []

  handlers : List Nat := []

structure Annot where

  specs : List (Option FnSpec)

  cuts : List (List (Nat × Cut))

  ranks : List Nat

  fuel : Nat

namespace Annot

def spec (A : Annot) (f : Nat) : Option FnSpec := (A.specs[f]?).join
def cutsOf (A : Annot) (f : Nat) : List (Nat × Cut) := A.cuts.getD f []
def cut (A : Annot) (f pc : Nat) : Option Cut := (A.cutsOf f).lookup pc
def rank (A : Annot) (f : Nat) : Nat := A.ranks.getD f 0
def pathFuel (A : Annot) : Nat := A.fuel

end Annot

structure Top where
  f : Nat
  args : List Value
  h : Heap
  rank : Nat
  measure : Measure

def CallLt (A : Annot) (T : Top) (g : Nat) (m : Measure) : Prop :=
  A.rank g < T.rank ∨ (A.rank g = T.rank ∧ Measure.Lt m T.measure)

def wpRes (r : Bool) (hs : List Nat) (h : Heap) (K : Nat → List Nat → Prop)
    (X : Bool → Heap → Prop) : Prop :=
  match r, hs with
  | true, c :: hs' => K c hs'
  | false, _ :: _ => False
  | r, [] => X r h

def wp (P : Program) (A : Annot) (T : Top) :
    Nat → (f pc : Nat) → (inl : Bool) → (bound : Option Measure) → (hs : List Nat) → Env → Heap →
    (Value → Heap → Prop) → (Heap → Prop) → (Bool → Heap → Prop) → Prop
  | 0, _, _, _, _, _, _, _, _, _, _ => False
  | n + 1, f, pc, inl, bound, hs, env, h, Q, E, X =>
    match P.stmt f pc with
    | none => False
    | some (.set d (.arg a)) =>
      wpRes true hs (P.exhaust h) (fun c hs' => wp P A T n f c inl bound hs' env (P.exhaust h) Q E X) X ∧
      ∃ v, env.arg a = some v ∧ wp P A T n f (pc + 1) inl bound hs (env.set d v) h Q E X
    | some (.set d (.prim p as)) =>
      ∃ vs, env.args as = some vs ∧ ∀ o, ∃ v h', p.impl (P.externalsAt o) vs h = some (v, h') ∧
        wp P A T n f (pc + 1) inl bound hs (env.set d v) h' Q E X ∧
        (p.mayExhaust = true → wpRes (!p.multiStep) hs (P.exhaust h)
          (fun c hs' => wp P A T n f c inl bound hs' env (P.exhaust h) Q E X) X)
    | some (.set d (.call g as)) =>
      ∃ vs, env.args as = some vs ∧
        wpRes true hs (P.exhaust h) (fun c hs' => wp P A T n f c inl bound hs' env (P.exhaust h) Q E X) X ∧
        match A.spec g with
        | some s =>
          s.pre vs h ∧ (∃ m, s.variant vs h m) ∧ (∀ m, s.variant vs h m → CallLt A T g m) ∧
            (∀ v h', s.post vs h v h' → wp P A T n f (pc + 1) inl bound hs (env.set d v) h' Q E X) ∧
            ∀ r h', wpRes r hs h' (fun c hs' => wp P A T n f c inl bound hs' env h' Q E X) X
        | none =>
          wp P A T n g 0 true bound [] (P.entry g vs) h
            (fun v h' => wp P A T n f (pc + 1) inl bound hs (env.set d v) h' Q E X)
            (fun h' =>
              match hs with
              | c :: hs' => wp P A T n f c inl bound hs' env h' Q E X
              | [] => E h')
            (fun r h' => wpRes r hs h' (fun c hs' => wp P A T n f c inl bound hs' env h' Q E X) X)
    | some (.goto t) => wp P A T n f t inl bound hs env h Q E X
    | some (.gotoIfNot c t) =>
      ∃ b, env.arg c = some (.bool b) ∧
        wp P A T n f (if b = true then pc + 1 else t) inl bound hs env h Q E X
    | some (.ret a) =>
      wpRes true hs (P.exhaust h) (fun c hs' => wp P A T n f c inl bound hs' env (P.exhaust h) Q E X) X ∧
      ∃ v, env.arg a = some v ∧ Q v h
    | some (.cut keep) =>
      match A.cut f pc with
      | some c =>
        inl = false ∧ hs = c.handlers ∧ c.inv T.args T.h (env.restrict keep) h ∧
          (∃ m, c.measure T.args T.h (env.restrict keep) h m) ∧
          ∀ m b, c.measure T.args T.h (env.restrict keep) h m → bound = some b → Measure.Lt m b
      | none => wp P A T n f (pc + 1) inl bound hs (env.restrict keep) h Q E X
    | some (.throw _) =>
      wpRes true hs (P.exhaust h) (fun c hs' => wp P A T n f c inl bound hs' env (P.exhaust h) Q E X) X ∧
      match hs with
      | c :: hs' => wp P A T n f c inl bound hs' env h Q E X
      | [] => E h
    | some (.rethrow a _) =>
      ∃ v, env.arg a = some v ∧
        wpRes true hs (P.exhaust h) (fun c hs' => wp P A T n f c inl bound hs' env (P.exhaust h) Q E X) X ∧
        (v.isExhaustion = false →
          match hs with
          | c :: hs' => wp P A T n f c inl bound hs' env h Q E X
          | [] => E h)
    | some (.enter c) => wp P A T n f (pc + 1) inl bound (c :: hs) env h Q E X
    | some (.leave k) => wp P A T n f (pc + 1) inl bound (hs.drop k) env h Q E X
    | some .fail => False

def VC (P : Program) (A : Annot) (f : Nat) (s : FnSpec) : Prop :=
  (∀ args h, s.pre args h → ∃ m, s.variant args h m) ∧
  (∀ args h m, s.pre args h → s.variant args h m →
    wp P A ⟨f, args, h, A.rank f, m⟩ A.pathFuel f 0 false none [] (P.entry f args) h
      (s.post args h) (fun _ => False) (fun _ _ => True)) ∧
  ∀ pc c, (pc, c) ∈ A.cutsOf f → ∀ args h₀ m₀, s.pre args h₀ → s.variant args h₀ m₀ →
    ∀ env h m, c.inv args h₀ env h → c.measure args h₀ env h m →
      wp P A ⟨f, args, h₀, A.rank f, m₀⟩ A.pathFuel f (pc + 1) false (some m) c.handlers env h
        (s.post args h₀) (fun _ => False) (fun _ _ => True)

end Vjl
