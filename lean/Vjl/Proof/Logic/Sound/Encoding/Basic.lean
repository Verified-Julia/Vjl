/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Interface
import Vjl.Proof.Lemmas

namespace Vjl.Logic

theorem getD_eq {α : Type u} (l : List α) (i : Nat) (d : α) : getD l i d = (l[i]?).getD d :=
  List.getD_eq_getElem?_getD

theorem memN_iff (n : Nat) (l : List Nat) : memN n l = true ↔ n ∈ l := by simp [memN]

theorem memN_false (n : Nat) (l : List Nat) : memN n l = false ↔ n ∉ l := by
  rw [← memN_iff]; simp

theorem IntTy.beqL_refl : ∀ t : IntTy, IntTy.beqL t t = true := by
  intro t; cases t <;> rfl

theorem Ty.beq_refl (a : Ty) : Ty.beq a a = true := by
  induction a using Ty.rec (motive_2 := fun as => Ty.beqs as as = true) with
  | int t => exact IntTy.beqL_refl t
  | tuple fs ih => exact ih
  | tagged g t ig it => simp only [Ty.beq, ig, it, Bool.and_self]
  | struct g fs ih => simp only [Ty.beq, Nat.beq_refl, ih, Bool.and_self]
  | vec e ih => exact ih
  | vecvec e ih => exact ih
  | list e ih => exact ih
  | mstruct g fs ih => simp only [Ty.beq, Nat.beq_refl, ih, Bool.and_self]
  | sym g => exact Nat.beq_refl g
  | nil => rfl
  | cons a as iha ihas => simp only [Ty.beqs, iha, ihas, Bool.and_self]
  | _ => rfl

theorem castT_rfl {α : Type} (h : α = α) (a : α) : castT h a = a := rfl

theorem SObj.vecAs_eq {e : Ty} {o : SObj} {xs : List e.M} (H : o.vecAs e = some xs) :
    ∃ r s n, o = .vec e r xs s n := by
  cases o with
  | vec e' r ys s n =>
    dsimp only [SObj.vecAs] at H
    split at H
    · rename_i hb
      have he := Ty.eq_of_beq e' e hb
      subst he
      cases H
      exact ⟨r, s, n, rfl⟩
    · cases H
  | _ => cases H

theorem SObj.vecvecAs_eq {e : Ty} {o : SObj} {xss : List (List e.M)} (H : o.vecvecAs e = some xss) :
    ∃ r refs s n, o = .vecvec e r refs xss s n := by
  cases o with
  | vecvec e' r refs yss s n =>
    dsimp only [SObj.vecvecAs] at H
    split at H
    · rename_i hb
      have he := Ty.eq_of_beq e' e hb
      subst he
      cases H
      exact ⟨r, refs, s, n, rfl⟩
    · cases H
  | _ => cases H

theorem SObj.vecAs_vec (e : Ty) (r : Nat) (xs : List e.M) (s : Stamp) (n : Nat) :
    (SObj.vec e r xs s n).vecAs e = some xs := by
  dsimp only [SObj.vecAs]
  split
  · rfl
  · rename_i hb; rw [Ty.beq_refl] at hb; cases hb

theorem SObj.vecvecAs_vecvec (e : Ty) (r : Nat) (refs : List Nat) (xss : List (List e.M)) (s : Stamp)
    (n : Nat) : (SObj.vecvec e r refs xss s n).vecvecAs e = some xss := by
  dsimp only [SObj.vecvecAs]
  split
  · rfl
  · rename_i hb; rw [Ty.beq_refl] at hb; cases hb

theorem SObj.enc_live {objs : List SObj} {k : Nat} {w : Value} (H : SVal.Enc objs (.obj k) w) :
    ∃ o, objs[k]? = some o ∧ o ≠ .none ∧ w = .ref o.ref := by
  cases H with
  | obj hk hl =>
    refine ⟨_, hk, ?_, rfl⟩
    rintro rfl
    rcases hl with h | ⟨_, _, _, _, _, _, h⟩ <;> cases h

theorem SObj.enc_of_live {objs : List SObj} {k : Nat} {o : SObj} (hk : objs[k]? = some o)
    (hl : o ≠ .none) : SVal.Enc objs (.obj k) (.ref o.ref) := by
  refine SVal.Enc.obj hk ?_
  cases o with
  | none => exact absurd rfl hl
  | vec => exact Or.inl rfl
  | cell => exact Or.inl rfl
  | vecvec e r refs xss s n => exact Or.inr ⟨e, r, refs, xss, s, n, rfl⟩

def ObjsSub (objs objs' : List SObj) : Prop :=
  ∀ (k : Nat) (o : SObj), objs[k]? = some o → o ≠ SObj.none → ∃ o', objs'[k]? = some o' ∧ o' ≠ SObj.none ∧ o'.ref = o.ref

theorem ObjsSub.refl (objs : List SObj) : ObjsSub objs objs :=
  fun _ o hk hl => ⟨o, hk, hl, rfl⟩

theorem ObjsSub.trans {a b c : List SObj} (h₁ : ObjsSub a b) (h₂ : ObjsSub b c) : ObjsSub a c := by
  intro k o hk hl
  obtain ⟨o', hk', hl', hr'⟩ := h₁ k o hk hl
  obtain ⟨o'', hk'', hl'', hr''⟩ := h₂ k o' hk' hl'
  exact ⟨o'', hk'', hl'', hr''.trans hr'⟩

mutual
theorem SVal.Enc.mono {objs objs' : List SObj} (hs : ObjsSub objs objs') :
    ∀ {v : SVal} {w : Value}, SVal.Enc objs v w → SVal.Enc objs' v w
  | _, _, .int h => .int h
  | _, _, .big => .big
  | _, _, .lit => .lit
  | _, _, .prop h => .prop h
  | _, _, .nothing => .nothing
  | _, _, .sym => .sym
  | _, _, .tuple h => .tuple (SVal.Encs.mono hs h)
  | _, _, .struct h => .struct (SVal.Encs.mono hs h)
  | _, _, .raw => .raw
  | _, _, .val h1 => .val h1
  | _, _, .obj hk hl => by
    obtain ⟨o, hk', hl', e⟩ := SObj.enc_live (SVal.Enc.obj hk hl)
    obtain ⟨o', hk'', hl'', hr⟩ := hs _ o hk' hl'
    rw [e, ← hr]
    exact SObj.enc_of_live hk'' hl''

theorem SVal.Encs.mono {objs objs' : List SObj} (hs : ObjsSub objs objs') :
    ∀ {vs : List SVal} {ws : List Value}, SVal.Encs objs vs ws → SVal.Encs objs' vs ws
  | _, _, .nil => .nil
  | _, _, .cons h hs' => .cons (SVal.Enc.mono hs h) (SVal.Encs.mono hs hs')
end

end Vjl.Logic
