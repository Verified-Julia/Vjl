/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Prim

namespace Vjl

inductive Res where
  | ok (v : Value) (h : Heap)

  | exc (kind : String) (h : Heap)

  | exhausted (resumable : Bool) (h : Heap)

  | err
  | timeout
  deriving Repr

def Oracle.now (o : Oracle) : Bool := o []

def Oracle.next (o : Oracle) : Oracle := fun p => o (false :: p)

def Oracle.inner (o : Oracle) : Oracle := fun p => o (true :: p)

def Program.externalsAt (P : Program) (o : Oracle) : List External := P.externals.map fun e => e o

def Value.exhaustion : Value := .struct 8 []

def Value.isExhaustion : Value → Bool
  | .struct g [] => g == 8
  | _ => false

def Program.exhaust (P : Program) (h : Heap) : Heap :=
  match P.exceptionCell with
  | some r => match h[r]? with
    | some (.mut 4 [_]) => h.set r (.mut 4 [Value.exhaustion])
    | _ => h
  | none => h

def resume (resumable : Bool) (hs : List Nat) (h : Heap) (handler : Nat → List Nat → Res) : Res :=
  match resumable, hs with
  | true, c :: hs' => handler c hs'
  | false, _ :: _ => .err
  | r, [] => .exhausted r h

def run (P : Program) : Oracle → (fuel : Nat) → (f pc : Nat) → (hs : List Nat) → Env → Heap → Res
  | _, 0, _, _, _, _, _ => .timeout
  | o, n + 1, f, pc, hs, env, h =>
    match P.stmt f pc with
    | none => .err
    | some (.set d (.arg a)) =>
      if o.now then resume true hs (P.exhaust h) fun c hs' => run P o.next n f c hs' env (P.exhaust h) else
      match env.arg a with
      | some v => run P o.next n f (pc + 1) hs (env.set d v) h
      | none => .err
    | some (.set d (.prim p as)) =>
      match env.args as with
      | some vs =>
        match p.run (P.externalsAt o) vs h with
        | .ok v h' =>
          if o.now && p.mayExhaust then
            resume (!p.multiStep) hs (P.exhaust h) fun c hs' => run P o.next n f c hs' env (P.exhaust h)
          else run P o.next n f (pc + 1) hs (env.set d v) h'
        | .exc kind h' =>
          if o.now then
            resume (!p.multiStep) hs (P.exhaust h) fun c hs' => run P o.next n f c hs' env (P.exhaust h)
          else match hs with
            | c :: hs' => run P o.next n f c hs' env h'
            | [] => .exc kind h'
        | .unsupported => .err
      | none => .err
    | some (.set d (.call g as)) =>
      match env.args as with
      | some vs =>
        if o.now then resume true hs (P.exhaust h) fun c hs' => run P o.next n f c hs' env (P.exhaust h) else
        match run P o.inner n g 0 [] (P.entry g vs) h with
        | .ok v h' => run P o.next n f (pc + 1) hs (env.set d v) h'
        | .exc kind h' =>
          match hs with
          | c :: hs' => run P o.next n f c hs' env h'
          | [] => .exc kind h'
        | .exhausted r h' => resume r hs h' fun c hs' => run P o.next n f c hs' env h'
        | r => r
      | none => .err
    | some (.goto t) => run P o.next n f t hs env h
    | some (.gotoIfNot c t) =>
      match env.arg c with
      | some (.bool true) => run P o.next n f (pc + 1) hs env h
      | some (.bool false) => run P o.next n f t hs env h
      | _ => .err
    | some (.ret a) =>
      if o.now then resume true hs (P.exhaust h) fun c hs' => run P o.next n f c hs' env (P.exhaust h) else
      match env.arg a with
      | some v => .ok v h
      | none => .err
    | some (.cut keep) => run P o.next n f (pc + 1) hs (env.restrict keep) h
    | some (.throw kind) =>
      if o.now then resume true hs (P.exhaust h) fun c hs' => run P o.next n f c hs' env (P.exhaust h) else
      match hs with
      | c :: hs' => run P o.next n f c hs' env h
      | [] => .exc kind h
    | some (.rethrow a kind) =>
      match env.arg a with
      | some v =>
        if o.now || v.isExhaustion then
          resume true hs (P.exhaust h) fun c hs' => run P o.next n f c hs' env (P.exhaust h) else
        match hs with
        | c :: hs' => run P o.next n f c hs' env h
        | [] => .exc kind h
      | none => .err
    | some (.enter c) => run P o.next n f (pc + 1) (c :: hs) env h
    | some (.leave k) => run P o.next n f (pc + 1) (hs.drop k) env h
    | some .fail => .err

def call (P : Program) (o : Oracle) (fuel f : Nat) (args : List Value) (h : Heap) : Res :=
  run P o fuel f 0 [] (P.entry f args) h

end Vjl
