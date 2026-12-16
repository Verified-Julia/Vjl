/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.State

namespace Vjl.Logic

structure RFn where
  nvars : Nat
  code : List Stmt
  lines : List String := []

structure RProg where
  fns : List RFn
  cell : Option Nat := none

def RFn.toFn (f : RFn) : Fn := ⟨f.nvars, f.code⟩

def RProg.denote (ext : List Library) (R : RProg) : Program := ⟨R.fns.map RFn.toFn, ext, R.cell⟩

def IntTy.inRangeB (t : IntTy) (x : Int) : Bool := decide (t.InRange x)

mutual
def Value.wfB : Value → Bool
  | .int t x => IntTy.inRangeB t x
  | .tuple vs => Value.wfsB vs
  | .struct _ vs => Value.wfsB vs
  | _ => true

def Value.wfsB : List Value → Bool
  | [] => true
  | v :: vs => Logic.Value.wfB v && Logic.Value.wfsB vs
end

def Arg.wfB : Arg → Bool
  | .var _ => true
  | .const v => Logic.Value.wfB v

def Arg.wfsB : List Arg → Bool
  | [] => true
  | a :: as => Logic.Arg.wfB a && Logic.Arg.wfsB as

def Stmt.wfB (n : Nat) : Stmt → Bool
  | .set d (.arg a) => Nat.blt d n && Logic.Arg.wfB a
  | .set d (.prim _ as) => Nat.blt d n && Logic.Arg.wfsB as
  | .set d (.call _ as) => Nat.blt d n && Logic.Arg.wfsB as
  | .gotoIfNot c _ => Logic.Arg.wfB c
  | .ret a => Logic.Arg.wfB a
  | .rethrow a _ => Logic.Arg.wfB a
  | .cut keep => Nat.beq keep.length n
  | _ => true

def RFn.wfB (f : RFn) : Bool := f.code.all (Stmt.wfB f.nvars)

def RProg.wfB (R : RProg) : Bool := R.fns.all RFn.wfB

def RProg.Denotes (R : RProg) (ext : List Library) (P : Program) : Prop :=
  R.denote ext = P ∧ R.wfB = true

end Vjl.Logic
