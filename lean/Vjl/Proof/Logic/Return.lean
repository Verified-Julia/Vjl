/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Prog

namespace Vjl.Logic

mutual
inductive ReturnShape : Ty → Type where
  | atom (t : Ty) (trackFresh : Bool) (name : String) : ReturnShape t
  | tuple {ts : List Ty} (fields : ReturnFields ts) : ReturnShape (.tuple ts)

inductive ReturnFields : List Ty → Type where
  | nil : ReturnFields []
  | cons {t ts} (head : ReturnShape t) (tail : ReturnFields ts) : ReturnFields (t :: ts)
end

mutual
def Ty.heapReturn (name : String) : (t : Ty) → Option (ReturnShape t)
  | .vec e => some (.atom (.vec e) true name)
  | .vecvec e => some (.atom (.vecvec e) true name)
  | .mstruct g fs => some (.atom (.mstruct g fs) true name)
  | .tuple ts => match Ty.returnFields name 1 ts with
    | (true, fs) => some (.tuple fs)
    | (false, _) => none
  | _ => none

def Ty.returnFields (tupleName : String) (index : Nat) : (ts : List Ty) → Bool × ReturnFields ts
  | [] => (false, .nil)
  | t :: ts =>
    let name := tupleName ++ "_" ++ toString index
    match Ty.heapReturn name t, Ty.returnFields tupleName (index + 1) ts with
    | some field, (_, tail) => (true, .cons field tail)
    | none, (managed, tail) => (managed, .cons (.atom t false name) tail)
end

def Ty.returnShape (t : Ty) : ReturnShape t :=
  match Ty.heapReturn "res" t with
  | some shape => shape
  | none => .atom t true "res"

def Ty.namedFields : List String → (ts : List Ty) → Option (ReturnFields ts)
  | [], [] => some .nil
  | n :: ns, t :: ts => match Ty.isPure t, Ty.namedFields ns ts with
    | true, some fs => some (.cons (.atom t false n) fs)
    | _, _ => none
  | _, _ => none

def Ty.namedShape (ns : List String) (t : Ty) : ReturnShape t :=
  match t with
  | .tuple ts => match ns, Ty.namedFields ns ts with
    | _ :: _, some fs => .tuple fs
    | _, _ => Ty.returnShape (.tuple ts)
  | t => t.returnShape

mutual
def ReturnShape.Holds (h : Heap) : {t : Ty} → ReturnShape t → Value → t.M → Prop
  | _, .atom t _ _, w, x => t.Holds h w x
  | _, .tuple fields, w, xs => ∃ ws, w = .tuple ws ∧ fields.Holds h ws xs

def ReturnFields.Holds (h : Heap) : {ts : List Ty} → ReturnFields ts → List Value → Ty.Ms ts → Prop
  | _, .nil, ws, _ => ws = []
  | _, .cons head tail, ws, (x, xs) =>
    ∃ w rest, ws = w :: rest ∧ head.Holds h w x ∧ tail.Holds h rest xs
end

mutual
def ReturnShape.Fresh (hlen : Nat) : {t : Ty} → ReturnShape t → Value → Prop
  | _, .atom _ true _, w => ∃ r, w = .ref r ∧ hlen ≤ r
  | _, .atom _ false _, _ => True
  | _, .tuple fields, w => ∀ ws, w = .tuple ws → fields.Fresh hlen ws

def ReturnFields.Fresh (hlen : Nat) : {ts : List Ty} → ReturnFields ts → List Value → Prop
  | _, .nil, _ => True
  | _, .cons head tail, w :: ws => head.Fresh hlen w ∧ tail.Fresh hlen ws
  | _, .cons _ _, [] => False
end

noncomputable section

mutual
def ReturnShape.read (objs : List SObj) : {t : Ty} → ReturnShape t → SVal → Option t.M
  | _, .atom t _ _, v => Ty.ofSVal objs t v
  | _, .tuple fields, .tuple vs => fields.read objs vs
  | _, .tuple _, _ => none

def ReturnFields.read (objs : List SObj) : {ts : List Ty} → ReturnFields ts → List SVal → Option (Ty.Ms ts)
  | _, .nil, [] => some ()
  | _, .cons head tail, v :: vs => match head.read objs v, tail.read objs vs with
    | some x, some xs => some (x, xs)
    | _, _ => none
  | _, _, _ => none
end

mutual
def ReturnShape.freshOk (st : St) : {t : Ty} → ReturnShape t → SVal → Bool
  | _, .atom _ false _, _ => true
  | _, .atom _ true _, .obj k => (st.obj k).stamp.isNew
  | _, .atom _ true _, _ => false
  | _, .tuple fields, .tuple vs => fields.freshOk st vs
  | _, .tuple _, _ => false

def ReturnFields.freshOk (st : St) : {ts : List Ty} → ReturnFields ts → List SVal → Bool
  | _, .nil, [] => true
  | _, .cons head tail, v :: vs => head.freshOk st v && tail.freshOk st vs
  | _, _, _ => false
end

end

end Vjl.Logic
