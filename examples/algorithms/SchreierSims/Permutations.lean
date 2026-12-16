/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.GroupTheory.Perm.Basic
import Mathlib.Algebra.Group.Subgroup.Basic
import Mathlib.Data.Fintype.Perm
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Algebra.BigOperators.Fin
import Vjl

open Vjl

noncomputable section

namespace SSMath

def IsP (n : Nat) (t : List Int) : Prop :=
  t.length = n ∧ (∀ i : Int, 1 ≤ i → i ≤ n → 1 ≤ t⟦i⟧ ∧ t⟦i⟧ ≤ n) ∧
    ∀ i j : Int, 1 ≤ i → i ≤ n → 1 ≤ j → j ≤ n → t⟦i⟧ = t⟦j⟧ → i = j

def comp (a b : List Int) : List Int := b.map (fun x => a⟦x⟧)

def ident (n : Nat) : List Int := (irange 1 n).map (fun i => i)

def toFun (n : Nat) (t : List Int) (i : Fin n) : Fin n :=
  ⟨(t⟦(i : Int) + 1⟧ - 1).toNat % n, Nat.mod_lt _ (Nat.lt_of_le_of_lt (Nat.zero_le _) i.isLt)⟩

theorem toFun_val {n : Nat} {t : List Int} (ht : IsP n t) (i : Fin n) :
    ((toFun n t i : Nat) : Int) + 1 = t⟦(i : Int) + 1⟧ := by
  have h := ht.2.1 ((i : Int) + 1) (by lia) (by have := i.isLt; lia)
  have hn : (t⟦(i : Int) + 1⟧ - 1).toNat < n := by lia
  show (((t⟦(i : Int) + 1⟧ - 1).toNat % n : Nat) : Int) + 1 = _
  rw [Nat.mod_eq_of_lt hn]; lia

theorem toFun_inj {n : Nat} {t : List Int} (ht : IsP n t) : Function.Injective (toFun n t) := by
  intro i j hij
  have h1 := toFun_val ht i
  have h2 := toFun_val ht j
  rw [hij] at h1
  have := ht.2.2 ((i : Int) + 1) ((j : Int) + 1) (by lia) (by have := i.isLt; lia) (by lia)
    (by have := j.isLt; lia) (by lia)
  exact Fin.ext (by lia)

theorem toFun_bij {n : Nat} {t : List Int} (h : IsP n t) : Function.Bijective (toFun n t) :=
  Finite.injective_iff_bijective.mp (toFun_inj h)

open Classical in
def toPerm (n : Nat) (t : List Int) : Equiv.Perm (Fin n) :=
  if h : IsP n t then Equiv.ofBijective (toFun n t) (toFun_bij h) else 1

def ofPerm {n : Nat} (p : Equiv.Perm (Fin n)) : List Int := List.ofFn (fun i => ((p i : Nat) : Int) + 1)

def gensP (n : Nat) (G : List (List Int)) : Set (Equiv.Perm (Fin n)) := {p | ∃ g ∈ G, toPerm n g = p}

def InClosure (n : Nat) (G : List (List Int)) (t : List Int) : Prop :=
  toPerm n t ∈ Subgroup.closure (gensP n G)

noncomputable def inv (n : Nat) (t : List Int) : List Int := ofPerm (toPerm n t)⁻¹

theorem toPerm_val {n : Nat} {t : List Int} (ht : IsP n t) (i : Fin n) :
    ((toPerm n t i : Nat) : Int) + 1 = t⟦(i : Int) + 1⟧ := by
  rw [toPerm, dite_eq_left ht]; exact toFun_val ht i

theorem ofPerm_length {n : Nat} (p : Equiv.Perm (Fin n)) : (ofPerm p).length = n :=
  List.length_ofFn

theorem ofPerm_get {n : Nat} (p : Equiv.Perm (Fin n)) (k : Nat) (h : k < (ofPerm p).length) :
    (ofPerm p)[k] = ((p ⟨k, by rw [ofPerm_length] at h; exact h⟩ : Nat) : Int) + 1 := by
  simp [ofPerm]

theorem ofPerm_idx {n : Nat} (p : Equiv.Perm (Fin n)) (i : Fin n) :
    (ofPerm p)⟦(i : Int) + 1⟧ = ((p i : Nat) : Int) + 1 := by
  rw [idx_succ_getElem _ (by rw [ofPerm_length]; exact i.isLt), ofPerm_get]

theorem ofPerm_idx' {n : Nat} (p : Equiv.Perm (Fin n)) (i : Int) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    (ofPerm p)⟦i⟧ = ((p ⟨(i - 1).toNat, by lia⟩ : Nat) : Int) + 1 := by
  have := ofPerm_idx p ⟨(i - 1).toNat, by lia⟩
  rwa [show ((((⟨(i - 1).toNat, by lia⟩ : Fin n) : Nat) : Int) + 1) = i by simp; lia] at this

theorem isP_ofPerm {n : Nat} (p : Equiv.Perm (Fin n)) : IsP n (ofPerm p) := by
  refine ⟨ofPerm_length p, fun i h1 h2 => ?_, fun i j h1 h2 h3 h4 he => ?_⟩
  · rw [ofPerm_idx' p i h1 h2]; have := (p ⟨(i - 1).toNat, by lia⟩).isLt; lia
  · rw [ofPerm_idx' p i h1 h2, ofPerm_idx' p j h3 h4] at he
    have h5 : (⟨(i - 1).toNat, by lia⟩ : Fin n) = ⟨(j - 1).toNat, by lia⟩ :=
      p.injective (Fin.ext (by lia))
    have := congrArg Fin.val h5; simp only at this; lia

theorem toPerm_ofPerm {n : Nat} (p : Equiv.Perm (Fin n)) : toPerm n (ofPerm p) = p := by
  ext i
  have := toPerm_val (isP_ofPerm p) i
  rw [ofPerm_idx] at this; lia

theorem ofPerm_toPerm {n : Nat} {t : List Int} (ht : IsP n t) : ofPerm (toPerm n t) = t := by
  apply List.ext_getElem (by rw [ofPerm_length, ht.1])
  intro k h1 h2
  rw [ofPerm_get, ← idx_succ_getElem _ h2]
  have hk : k < n := by rw [ofPerm_length] at h1; exact h1
  exact toPerm_val ht ⟨k, hk⟩

theorem comp_ofPerm {n : Nat} (a b : Equiv.Perm (Fin n)) : comp (ofPerm a) (ofPerm b) = ofPerm (a * b) := by
  apply List.ext_getElem (by simp only [comp, List.length_map, ofPerm_length])
  intro k h1 h2
  simp only [comp, List.getElem_map]
  rw [ofPerm_get, ofPerm_get, ofPerm_idx]; rfl

theorem toPerm_comp {n : Nat} {a b : List Int} (ha : IsP n a) (hb : IsP n b) :
    toPerm n (comp a b) = toPerm n a * toPerm n b := by
  rw [← ofPerm_toPerm ha, ← ofPerm_toPerm hb, comp_ofPerm, toPerm_ofPerm, toPerm_ofPerm, toPerm_ofPerm]

theorem isP_comp {n : Nat} {a b : List Int} (ha : IsP n a) (hb : IsP n b) : IsP n (comp a b) := by
  rw [← ofPerm_toPerm ha, ← ofPerm_toPerm hb, comp_ofPerm]; exact isP_ofPerm _

theorem ident_eq (n : Nat) : ident n = ofPerm (1 : Equiv.Perm (Fin n)) := by
  apply List.ext_getElem (by simp [ident, irange, ofPerm_length])
  intro k h1 h2
  rw [ofPerm_get]; simp [ident, irange]; lia

theorem inv_eq {n : Nat} (t : List Int) : inv n t = ofPerm (toPerm n t)⁻¹ := rfl

end SSMath

end
