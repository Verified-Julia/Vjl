/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Index
import Vjl.Proof.Sound

namespace Vjl.Logic

mutual
@[reducible] def Ty.M : Ty → Type
  | .int _ => Int
  | .big => Int
  | .bool => Bool
  | .float => Binary64
  | .str => Str
  | .nothing => Unit
  | .sym _ => Unit
  | .tagged _ t => Ty.M t
  | .raw => Value
  | .tuple fs => Ty.Ms fs
  | .struct _ fs => Ty.Ms fs
  | .vec e => List (Ty.M e)
  | .vecvec e => List (List (Ty.M e))
  | .list e => List (Ty.M e)
  | .mstruct _ fs => Ty.Ms fs

@[reducible] def Ty.Ms : List Ty → Type
  | [] => Unit
  | t :: ts => Ty.M t × Ty.Ms ts
end

@[reducible] def Ty.RM : Ty → Type
  | .vec _ => Nat
  | .vecvec _ => Nat × List Nat
  | .mstruct _ _ => Nat
  | _ => Unit

@[reducible] def Named (_n : String) (α : Type) : Type := α

theorem IntTy.eq_of_beqL : ∀ {a b : IntTy}, IntTy.beqL a b = true → a = b := by
  intro a b h; cases a <;> cases b <;> first | rfl | exact absurd h (by decide)

theorem Ty.eq_of_beq (a : Ty) : ∀ b, Ty.beq a b = true → a = b := by
  induction a using Ty.rec (motive_2 := fun as => ∀ bs, Ty.beqs as bs = true → as = bs) with
  | tagged g a ig ia => intro b h; cases b <;> simp [Ty.beq] at h; rw [ig _ h.1, ia _ h.2]
  | int t => intro b h; cases b <;> simp [Ty.beq] at h; rw [IntTy.eq_of_beqL h]
  | tuple fs ih => intro b h; cases b <;> simp [Ty.beq] at h; rw [ih _ h]
  | struct g fs ih => intro b h; cases b <;> simp [Ty.beq] at h; rw [h.1, ih _ h.2]
  | vec e ih => intro b h; cases b <;> simp [Ty.beq] at h; rw [ih _ h]
  | vecvec e ih => intro b h; cases b <;> simp [Ty.beq] at h; rw [ih _ h]
  | list e ih => intro b h; cases b <;> simp [Ty.beq] at h; rw [ih _ h]
  | mstruct g fs ih => intro b h; cases b <;> simp [Ty.beq] at h; rw [h.1, ih _ h.2]
  | sym g => intro b h; cases b <;> simp [Ty.beq] at h; rw [h]
  | nil => rename_i bs h; cases bs <;> simp [Ty.beqs] at h; rfl
  | cons a as iha ihas => rename_i bs h; cases bs <;> simp [Ty.beqs] at h; rw [iha _ h.1, ihas _ h.2]
  | _ => intro b h; cases b <;> simp [Ty.beq] at h <;> rfl

mutual
def Ty.enc : (t : Ty) → t.M → Value
  | .int t, x => .int t x
  | .big, x => .big x
  | .bool, b => .bool b
  | .float, f => .float f
  | .str, s => .str s
  | .nothing, _ => .nothing
  | .sym g, _ => .sym g
  | .tagged _ t, v => Ty.enc t v
  | .raw, v => v
  | .tuple fs, x => .tuple (Ty.encs fs x)
  | .struct g fs, x => .struct g (Ty.encs fs x)
  | .vec e, xs => .tuple (xs.map (Ty.enc e))
  | .vecvec e, xss => .tuple (xss.map fun xs => .tuple (xs.map (Ty.enc e)))
  | .list e, xs => .tuple (xs.map (Ty.enc e))
  | .mstruct g fs, x => .struct g (Ty.encs fs x)

def Ty.encs : (ts : List Ty) → Ty.Ms ts → List Value
  | [], _ => []
  | t :: ts, (x, xs) => Ty.enc t x :: Ty.encs ts xs
end

mutual
def Ty.ok : (t : Ty) → t.M → Prop
  | .tagged _ t, x => Ty.ok t x
  | .int t, x => t.InRange x
  | .tuple fs, x => Ty.oks fs x
  | .struct _ fs, x => Ty.oks fs x
  | .vec e, xs => (∀ x ∈ xs, Ty.ok e x) ∧ IntTy.i64.InRange xs.length
  | .list e, xs => (∀ x ∈ xs, Ty.ok e x) ∧ IntTy.i64.InRange xs.length
  | .mstruct _ fs, x => Ty.oks fs x
  | .vecvec e, xss =>
    (∀ xs ∈ xss, (∀ x ∈ xs, Ty.ok e x) ∧ IntTy.i64.InRange xs.length) ∧
      IntTy.i64.InRange xss.length
  | .big, _ | .bool, _ | .float, _ | .str, _ | .nothing, _ | .sym _, _ | .raw, _ => True

def Ty.oks : (ts : List Ty) → Ty.Ms ts → Prop
  | [], _ => True
  | t :: ts, (x, xs) => Ty.ok t x ∧ Ty.oks ts xs
end

mutual
@[reducible] def Ty.inh : (t : Ty) → Inhabited t.M
  | .int _ => Int.instInhabited
  | .big => Int.instInhabited
  | .bool => instInhabitedBool
  | .float => inferInstanceAs (Inhabited Binary64)
  | .str => instInhabitedList
  | .nothing => instInhabitedPUnit
  | .sym _ => instInhabitedPUnit
  | .tagged _ t => Ty.inh t
  | .raw => ⟨.nothing⟩
  | .tuple fs => Ty.inhs fs
  | .struct _ fs => Ty.inhs fs
  | .vec _ => instInhabitedList
  | .vecvec _ => instInhabitedList
  | .list _ => instInhabitedList
  | .mstruct _ fs => Ty.inhs fs

@[reducible] def Ty.inhs : (ts : List Ty) → Inhabited (Ty.Ms ts)
  | [] => instInhabitedPUnit
  | t :: ts => @instInhabitedProd _ _ (Ty.inh t) (Ty.inhs ts)
end

def Ty.Holds (h : Heap) : (t : Ty) → Value → t.M → Prop
  | .vec e, w, xs => ∃ r, w = .ref r ∧ IsVec h r (Ty.enc e) (Ty.ok e) xs e
  | .vecvec e, w, xss => ∃ r refs, w = .ref r ∧ IsVecVec h r refs (Ty.enc e) (Ty.ok e) xss e
  | .int t, w, x => w = Ty.enc (.int t) x ∧ Ty.ok (.int t) x
  | .big, w, x => w = Ty.enc .big x ∧ Ty.ok .big x
  | .bool, w, x => w = Ty.enc .bool x ∧ Ty.ok .bool x
  | .float, w, x => w = Ty.enc .float x ∧ Ty.ok .float x
  | .str, w, x => w = Ty.enc .str x ∧ Ty.ok .str x
  | .nothing, w, x => w = Ty.enc .nothing x ∧ Ty.ok .nothing x
  | .sym g, w, x => w = Ty.enc (.sym g) x ∧ Ty.ok (.sym g) x
  | .tagged g t, w, x => w = Ty.enc (.tagged g t) x ∧ Ty.ok (.tagged g t) x
  | .raw, w, x => w = Ty.enc .raw x ∧ Ty.ok .raw x
  | .tuple fs, w, x => w = Ty.enc (.tuple fs) x ∧ Ty.ok (.tuple fs) x
  | .struct g fs, w, x => w = Ty.enc (.struct g fs) x ∧ Ty.ok (.struct g fs) x
  | .list e, w, x => w = Ty.enc (.list e) x ∧ Ty.ok (.list e) x
  | .mstruct g fs, w, x => ∃ r, w = .ref r ∧ h[r]? = some (.mut g (Ty.encs fs x)) ∧ Ty.oks fs x

def Ty.HoldsAll (h : Heap) : (ts : List Ty) → List Value → Ty.Ms ts → Prop
  | [], ws, _ => ws = []
  | t :: ts, ws, (x, xs) => ∃ w ws', ws = w :: ws' ∧ Ty.Holds h t w x ∧ Ty.HoldsAll h ts ws' xs

def Ty.Ms.nth : (ts : List Ty) → Ty.Ms ts → Nat → Option (Σ t : Ty, t.M)
  | [], _, _ => none
  | t :: _, (x, _), 0 => some ⟨t, x⟩
  | _ :: ts, (_, xs), i + 1 => Ty.Ms.nth ts xs i

structure MV where
  ty : Ty
  val : ty.M
  ref : ty.RM

def MV.ok (m : MV) : Prop := Ty.ok m.ty m.val

def MV.oks : List MV → Prop
  | [] => True
  | m :: ms => m.ok ∧ MV.oks ms

def headD : List String → String
  | [] => "x"
  | n :: _ => n

def tailL : List String → List String
  | [] => []
  | _ :: ns => ns

def Ty.forallRef (n : String) : (t : Ty) → (t.RM → Prop) → Prop
  | .vec _, K => ∀ r : Named (n ++ "_ref") Nat, K r
  | .vecvec _, K => ∀ r : Named (n ++ "_ref") Nat, ∀ rs : Named (n ++ "_refs") (List Nat), K (r, rs)
  | .int _, K => K ()
  | .big, K => K ()
  | .bool, K => K ()
  | .float, K => K ()
  | .str, K => K ()
  | .nothing, K => K ()
  | .sym _, K => K ()
  | .raw, K | .tagged _ _, K => K ()
  | .tuple _, K => K ()
  | .struct _ _, K => K ()
  | .list _, K => K ()
  | .mstruct _ _, K => ∀ r : Named (n ++ "_ref") Nat, K r

def Ty.Bind : (ns : List String) → (ts : List Ty) → (Ty.Ms ts → List MV → Prop) → Prop
  | _, [], K => K () []
  | ns, t :: ts, K =>
    Ty.forallRef (headD ns) t fun r => ∀ x : Named (headD ns) t.M,
      Ty.Bind (tailL ns) ts fun xs ms => K (x, xs) (⟨t, x, r⟩ :: ms)

def Ty.noRef : (t : Ty) → t.RM
  | .vec _ => 0
  | .vecvec _ => (0, [])
  | .mstruct _ _ => 0
  | .int _ | .big | .bool | .float | .str | .nothing | .sym _ | .raw | .tagged _ _ | .tuple _ | .struct _ _ | .list _ => ()

def Ty.BindV : (ns : List String) → (ts : List Ty) → (Ty.Ms ts → List MV → Prop) → Prop
  | _, [], K => K () []
  | ns, t :: ts, K =>
    ∀ x : Named (headD ns) t.M,
      Ty.BindV (tailL ns) ts fun xs ms => K (x, xs) (⟨t, x, Ty.noRef t⟩ :: ms)

end Vjl.Logic
