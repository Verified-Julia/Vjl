/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import SchreierSims.Permutations
import Vjl.Proof.Lemmas

open Vjl

noncomputable section

namespace SSMath

def siftFrom (n : Nat) (T : List (List Int)) (h : List Int) (i : Nat) : Option (Int × List Int) :=
  if i < n then
    if (i : Int) + 1 < h⟦(i : Int) + 1⟧ then
      if T⟦(i : Int) * n + h⟦(i : Int) + 1⟧⟧ = [] then some ((i : Int) * n + h⟦(i : Int) + 1⟧, h)
      else siftFrom n T (comp (inv n T⟦(i : Int) * n + h⟦(i : Int) + 1⟧⟧) h) (i + 1)
    else siftFrom n T h (i + 1)
  else none
termination_by n - i

def insertT (n : Nat) (T : List (List Int)) (g : List Int) : List (List Int) :=
  match siftFrom n T g 0 with
  | some (s, h) => T⟦s ↦ h⟧
  | none => T

def Entry (n : Nat) (G : List (List Int)) (i j : Nat) (t : List Int) : Prop :=
  IsP n t ∧ i + 1 < j + 1 ∧ t⟦(i : Int) + 1⟧ = (j : Int) + 1 ∧
    (∀ k : Nat, k < i → t⟦(k : Int) + 1⟧ = (k : Int) + 1) ∧ InClosure n G t

def Good (n : Nat) (G : List (List Int)) (T : List (List Int)) : Prop :=
  T.length = n * n ∧ ∀ i j : Nat, i < n → j < n →
    T⟦(i : Int) * n + j + 1⟧ = [] ∨ Entry n G i j T⟦(i : Int) * n + j + 1⟧

def entries (T : List (List Int)) : List (List Int) := T.filter (fun t => t ≠ [])

def Cov (n : Nat) (G : List (List Int)) (T : List (List Int)) : Prop :=
  ∀ g ∈ G, toPerm n g ∈ Subgroup.closure (gensP n (entries T))

def Complete (n : Nat) (T : List (List Int)) : Prop :=
  ∀ a b : Int, 1 ≤ a → a ≤ n * n → 1 ≤ b → b ≤ n * n → T⟦a⟧ ≠ [] → T⟦b⟧ ≠ [] →
    siftFrom n T (comp T⟦a⟧ T⟦b⟧) 0 = none

def empties (T : List (List Int)) : Nat := T.countP (fun t => t = [])

def levelCount (n : Nat) (T : List (List Int)) (i : Nat) : Nat :=
  ((List.range n).filter (fun j => T⟦(i : Int) * n + j + 1⟧ ≠ [])).length

def reach (G : List (List Int)) (g target : List Int) : Nat → Prop
  | 0 => g = target
  | d + 1 => g = target ∨ ∃ s ∈ G, reach G (comp s g) target d

def decode (n : Nat) (c : Int) : List Int :=
  (irange 1 n).map (fun i => Int.fmod (Int.fdiv c ((n : Int) ^ (i - 1).toNat)) n + 1)

def slot (n : Nat) (T : List (List Int)) (i j : Nat) : List Int := T⟦(i : Int) * n + j + 1⟧

def ent (n : Nat) (T : List (List Int)) (i j : Nat) : Equiv.Perm (Fin n) := toPerm n (slot n T i j)

def Fix {n : Nat} (k : Nat) (p : Equiv.Perm (Fin n)) : Prop := ∀ m : Fin n, (m : Nat) < k → p m = m

theorem slot_lt {n i j : Nat} (hi : i < n) (hj : j < n) : i * n + j < n * n :=
  calc i * n + j < i * n + n := by lia
    _ = (i + 1) * n := (Nat.succ_mul i n).symm
    _ ≤ n * n := Nat.mul_le_mul_right _ hi

theorem slot_eq (n : Nat) (T : List (List Int)) (i j : Nat) : slot n T i j = T.getD (i * n + j) [] := by
  rw [slot, idx]; congr 1; lia

theorem slot_inj {n i j i' j' : Nat} (hj : j < n) (hj' : j' < n) (h : i * n + j = i' * n + j') :
    i = i' ∧ j = j' := by
  have h1 : (i * n + j) % n = j := by rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj]
  have h2 : (i' * n + j') % n = j' := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hj']
  have hjj : j = j' := by rw [← h1, ← h2, h]
  subst hjj
  have hn : 0 < n := by lia
  exact ⟨Nat.eq_of_mul_eq_mul_right hn (by lia), rfl⟩

theorem slot_of {n : Nat} {a : Int} (h1 : 1 ≤ a) (h2 : a ≤ n * n) :
    ∃ i j : Nat, i < n ∧ j < n ∧ a = (i : Int) * n + j + 1 := by
  have hm : (a - 1).toNat < n * n := by
    have : ((a - 1).toNat : Int) < (n * n : Nat) := by push_cast; lia
    exact_mod_cast this
  have hn : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · subst h; lia
    · exact h
  refine ⟨(a - 1).toNat / n, (a - 1).toNat % n, (Nat.div_lt_iff_lt_mul hn).2 hm, Nat.mod_lt _ hn, ?_⟩
  have h := Nat.div_add_mod' ((a - 1).toNat) n
  have : (((a - 1).toNat / n * n + (a - 1).toNat % n : Nat) : Int) = (a - 1).toNat := by rw [h]
  push_cast at this; lia

theorem mem_entries {T : List (List Int)} {t : List Int} : t ∈ entries T ↔ t ∈ T ∧ t ≠ [] := by
  simp [entries]

theorem slot_mem {n : Nat} {T : List (List Int)} (hl : T.length = n * n) {i j : Nat} (hi : i < n)
    (hj : j < n) : slot n T i j ∈ T := by
  rw [slot_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [hl]; exact slot_lt hi hj)]
  exact List.getElem_mem _

theorem good_slot {n : Nat} {G T : List (List Int)} (hT : Good n G T) {i j : Nat} (hi : i < n)
    (hj : j < n) (hs : slot n T i j ≠ []) : Entry n G i j (slot n T i j) := by
  rcases hT.2 i j hi hj with h | h
  · exact absurd h hs
  · exact h

theorem good_entry {n : Nat} {G T : List (List Int)} (hT : Good n G T) {a : Int} (h1 : 1 ≤ a)
    (h2 : a ≤ n * n) (ha : T⟦a⟧ ≠ []) : IsP n T⟦a⟧ ∧ InClosure n G T⟦a⟧ := by
  obtain ⟨i, j, hi, hj, rfl⟩ := slot_of h1 h2
  have := good_slot hT hi hj ha
  exact ⟨this.1, this.2.2.2.2⟩

theorem good_entries {n : Nat} {G T : List (List Int)} (hT : Good n G T) {t : List Int}
    (ht : t ∈ entries T) : IsP n t ∧ InClosure n G t := by
  rw [mem_entries] at ht
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht.1
  rw [← idx_succ_getElem _ hk] at ht ⊢
  have : k < n * n := hT.1 ▸ hk
  exact good_entry hT (by lia) (by exact_mod_cast this) ht.2

theorem gens_le {n : Nat} {G T : List (List Int)} (hT : Good n G T) :
    gensP n (entries T) ⊆ Subgroup.closure (gensP n G) := by
  rintro _ ⟨t, ht, rfl⟩
  exact (good_entries hT ht).2

theorem ent_facts {n : Nat} {G T : List (List Int)} (hT : Good n G T) {i j : Nat} (hi : i < n)
    (hj : j < n) (hs : slot n T i j ≠ []) :
    ofPerm (ent n T i j) = slot n T i j ∧ i < j ∧ ent n T i j ⟨i, hi⟩ = ⟨j, hj⟩ ∧ Fix i (ent n T i j) ∧
      ent n T i j ∈ gensP n (entries T) := by
  have he := good_slot hT hi hj hs
  refine ⟨ofPerm_toPerm he.1, by have := he.2.1; lia, ?_, ?_, ⟨_, mem_entries.2 ⟨slot_mem hT.1 hi hj, hs⟩, rfl⟩⟩
  · unfold ent
    have := toPerm_val he.1 ⟨i, hi⟩
    rw [he.2.2.1] at this
    exact Fin.ext (by simp only at this ⊢; lia)
  · intro m hm
    unfold ent
    have := toPerm_val he.1 m
    rw [he.2.2.2.1 m hm] at this
    exact Fin.ext (by lia)

theorem fix_mul {n k : Nat} {a b : Equiv.Perm (Fin n)} (ha : Fix k a) (hb : Fix k b) : Fix k (a * b) := by
  intro m hm; rw [Equiv.Perm.mul_apply, hb m hm, ha m hm]

theorem fix_inv {n k : Nat} {a : Equiv.Perm (Fin n)} (ha : Fix k a) : Fix k a⁻¹ := by
  intro m hm; rw [Equiv.Perm.inv_eq_iff_eq, ha m hm]

theorem fix_one {n : Nat} (k : Nat) : Fix k (1 : Equiv.Perm (Fin n)) := fun _ _ => rfl

theorem fix_zero {n : Nat} (p : Equiv.Perm (Fin n)) : Fix 0 p := fun _ h => absurd h (Nat.not_lt_zero _)

theorem fix_mono {n k l : Nat} {a : Equiv.Perm (Fin n)} (h : l ≤ k) (ha : Fix k a) : Fix l a :=
  fun m hm => ha m (by lia)

theorem fix_succ {n k : Nat} {a : Equiv.Perm (Fin n)} (ha : Fix k a) (hk : k < n)
    (h : a ⟨k, hk⟩ = ⟨k, hk⟩) : Fix (k + 1) a := by
  intro m hm
  rcases Nat.lt_succ_iff_lt_or_eq.1 hm with h' | h'
  · exact ha m h'
  · have : m = ⟨k, hk⟩ := Fin.ext h'
    rw [this, h]

theorem fix_ge {n k : Nat} {a : Equiv.Perm (Fin n)} (ha : Fix k a) (hk : k < n) : k ≤ (a ⟨k, hk⟩ : Nat) := by
  by_contra h
  have h1 := ha (a ⟨k, hk⟩) (by lia)
  have h2 := congrArg Fin.val (a.injective h1)
  simp only at h2; lia

theorem fix_all {n k : Nat} {a : Equiv.Perm (Fin n)} (ha : Fix k a) (hk : n ≤ k) : a = 1 := by
  ext m; rw [ha m (by have := m.isLt; lia)]; rfl

theorem sift_ge {n : Nat} {T : List (List Int)} {h : List Int} {k : Nat} (hk : n ≤ k) :
    siftFrom n T h k = none := by
  rw [siftFrom, ite_eq_right (by lia)]

theorem ofPerm_at {n k : Nat} (p : Equiv.Perm (Fin n)) (hk : k < n) :
    (ofPerm p)⟦(k : Int) + 1⟧ = ((p ⟨k, hk⟩ : Nat) : Int) + 1 := ofPerm_idx p ⟨k, hk⟩

theorem sf_fix {n : Nat} {T : List (List Int)} {p : Equiv.Perm (Fin n)} {k : Nat} (hk : k < n)
    (h : p ⟨k, hk⟩ = ⟨k, hk⟩) : siftFrom n T (ofPerm p) k = siftFrom n T (ofPerm p) (k + 1) := by
  have e := ofPerm_at p hk
  rw [h] at e
  conv_lhs => rw [siftFrom]
  rw [ite_eq_left hk, ite_eq_right (by simp only at e; lia)]

theorem sf_move {n : Nat} {T : List (List Int)} {p : Equiv.Perm (Fin n)} {k j : Nat} (hk : k < n)
    (hj : j < n) (h : p ⟨k, hk⟩ = ⟨j, hj⟩) (hkj : k < j) (hs : slot n T k j ≠ []) :
    siftFrom n T (ofPerm p) k = siftFrom n T (ofPerm ((ent n T k j)⁻¹ * p)) (k + 1) := by
  have e := ofPerm_at p hk
  rw [h] at e
  simp only at e
  have es : T⟦(k : Int) * n + (ofPerm p)⟦(k : Int) + 1⟧⟧ = slot n T k j := by
    rw [e, slot, ← Int.add_assoc]
  conv_lhs => rw [siftFrom]
  rw [ite_eq_left hk, ite_eq_left (by lia), es, ite_eq_right hs, ent, inv_eq, comp_ofPerm]

theorem sf_empty {n : Nat} {T : List (List Int)} {p : Equiv.Perm (Fin n)} {k j : Nat} (hk : k < n)
    (hj : j < n) (h : p ⟨k, hk⟩ = ⟨j, hj⟩) (hkj : k < j) (hs : slot n T k j = []) :
    siftFrom n T (ofPerm p) k = some ((k : Int) * n + j + 1, ofPerm p) := by
  have e := ofPerm_at p hk
  rw [h] at e
  simp only at e
  have es : T⟦(k : Int) * n + (ofPerm p)⟦(k : Int) + 1⟧⟧ = slot n T k j := by
    rw [e, slot, ← Int.add_assoc]
  conv_lhs => rw [siftFrom]
  rw [ite_eq_left hk, ite_eq_left (by lia), es, ite_eq_left hs, e, ← Int.add_assoc]

theorem sf_skip {n : Nat} {T : List (List Int)} {p : Equiv.Perm (Fin n)} {m l : Nat} (hml : m ≤ l)
    (hp : Fix l p) : siftFrom n T (ofPerm p) m = siftFrom n T (ofPerm p) l := by
  induction l, hml using Nat.le_induction with
  | base => rfl
  | succ l hml ih =>
    rw [ih (fix_mono (Nat.le_succ l) hp)]
    by_cases hl : l < n
    · exact sf_fix hl (hp ⟨l, hl⟩ (Nat.lt_succ_self l))
    · rw [sift_ge (by lia), sift_ge (by lia)]

def InU (n : Nat) (T : List (List Int)) (k : Nat) (u : Equiv.Perm (Fin n)) : Prop :=
  u = 1 ∨ ∃ j, j < n ∧ slot n T k j ≠ [] ∧ u = ent n T k j

def Sf (n : Nat) (T : List (List Int)) (k : Nat) (p : Equiv.Perm (Fin n)) : Prop :=
  siftFrom n T (ofPerm p) k = none

theorem fix_ent {n : Nat} {T : List (List Int)} {k j : Nat} {hk : k < n} {hj : j < n}
    {p : Equiv.Perm (Fin n)} (hp : Fix k p) (hf : Fix k (ent n T k j)) (he : ent n T k j ⟨k, hk⟩ = ⟨j, hj⟩)
    (hpk : p ⟨k, hk⟩ = ⟨j, hj⟩) : Fix (k + 1) ((ent n T k j)⁻¹ * p) := by
  refine fix_succ (fix_mul (fix_inv hf) hp) hk ?_
  rw [Equiv.Perm.mul_apply, Equiv.Perm.inv_eq_iff_eq, he, hpk]

theorem dec {n : Nat} {G T : List (List Int)} (hT : Good n G T) {k : Nat} (hk : k < n)
    {p : Equiv.Perm (Fin n)} (hp : Fix k p) :
    Sf n T k p ↔ ∃ u s, InU n T k u ∧ Fix (k + 1) s ∧ Sf n T (k + 1) s ∧ p = u * s := by
  constructor
  · intro h
    rcases Nat.eq_or_lt_of_le (fix_ge hp hk) with he | hlt
    · have hpk : p ⟨k, hk⟩ = ⟨k, hk⟩ := Fin.ext he.symm
      refine ⟨1, p, Or.inl rfl, fix_succ hp hk hpk, ?_, (one_mul p).symm⟩
      unfold Sf at h ⊢; rwa [← sf_fix hk hpk]
    · have hpk : p ⟨k, hk⟩ = ⟨(p ⟨k, hk⟩ : Nat), (p ⟨k, hk⟩).isLt⟩ := rfl
      by_cases hs : slot n T k (p ⟨k, hk⟩) = []
      · unfold Sf at h; rw [sf_empty hk _ hpk hlt hs] at h; cases h
      · obtain ⟨_, _, he, hf, _⟩ := ent_facts hT hk (p ⟨k, hk⟩).isLt hs
        refine ⟨ent n T k (p ⟨k, hk⟩), (ent n T k (p ⟨k, hk⟩))⁻¹ * p,
          Or.inr ⟨_, (p ⟨k, hk⟩).isLt, hs, rfl⟩, fix_ent hp hf he hpk, ?_, (mul_inv_cancel_left _ _).symm⟩
        unfold Sf at h ⊢; rwa [← sf_move hk _ hpk hlt hs]
  · rintro ⟨u, s, hu, hs, hsf, rfl⟩
    rcases hu with rfl | ⟨j, hj, hne, rfl⟩
    · rw [one_mul]; unfold Sf at hsf ⊢; rwa [sf_fix hk (hs ⟨k, hk⟩ (Nat.lt_succ_self k))]
    · obtain ⟨_, hkj, he, _, _⟩ := ent_facts hT hk hj hne
      have hpk : (ent n T k j * s) ⟨k, hk⟩ = ⟨j, hj⟩ := by
        rw [Equiv.Perm.mul_apply, hs ⟨k, hk⟩ (Nat.lt_succ_self k), he]
      unfold Sf at hsf ⊢; rwa [sf_move hk hj hpk hkj hne, inv_mul_cancel_left]

theorem sf_mem {n : Nat} {G T : List (List Int)} (hT : Good n G T) (H : Subgroup (Equiv.Perm (Fin n)))
    (hH : gensP n (entries T) ⊆ H) :
    ∀ d k (p : Equiv.Perm (Fin n)), n ≤ k + d → Fix k p → Sf n T k p → p ∈ H
  | 0, k, p, hd, hp, _ => by rw [fix_all hp (by lia)]; exact H.one_mem
  | d + 1, k, p, hd, hp, hs => by
    by_cases hk : k < n
    · obtain ⟨u, s, hu, hs1, hs2, rfl⟩ := (dec hT hk hp).1 hs
      refine H.mul_mem ?_ (sf_mem hT H hH d (k + 1) s (by lia) hs1 hs2)
      rcases hu with rfl | ⟨j, hj, hne, rfl⟩
      · exact H.one_mem
      · exact hH (ent_facts hT hk hj hne).2.2.2.2
    · rw [fix_all hp (by lia)]; exact H.one_mem

theorem sf_some {n : Nat} {G T : List (List Int)} (hT : Good n G T) :
    ∀ d k (p : Equiv.Perm (Fin n)) (s : Int) (h' : List Int), n ≤ k + d → Fix k p →
      siftFrom n T (ofPerm p) k = some (s, h') →
      ∃ i j q, ∃ (hi : i < n) (hj : j < n), i < j ∧ s = (i : Int) * n + j + 1 ∧ slot n T i j = [] ∧
        h' = ofPerm q ∧ Fix i q ∧ q ⟨i, hi⟩ = ⟨j, hj⟩ ∧
        ∀ H : Subgroup (Equiv.Perm (Fin n)), gensP n (entries T) ⊆ H → (p ∈ H ↔ q ∈ H)
  | 0, k, p, s, h', hd, hp, hs => by rw [sift_ge (by lia)] at hs; cases hs
  | d + 1, k, p, s, h', hd, hp, hs => by
    by_cases hk : k < n
    · rcases Nat.eq_or_lt_of_le (fix_ge hp hk) with he | hlt
      · have hpk : p ⟨k, hk⟩ = ⟨k, hk⟩ := Fin.ext he.symm
        rw [sf_fix hk hpk] at hs
        exact sf_some hT d (k + 1) p s h' (by lia) (fix_succ hp hk hpk) hs
      · have hpk : p ⟨k, hk⟩ = ⟨(p ⟨k, hk⟩ : Nat), (p ⟨k, hk⟩).isLt⟩ := rfl
        by_cases hsl : slot n T k (p ⟨k, hk⟩) = []
        · rw [sf_empty hk _ hpk hlt hsl] at hs
          cases hs
          exact ⟨k, _, p, hk, _, hlt, rfl, hsl, rfl, hp, hpk, fun _ _ => Iff.rfl⟩
        · obtain ⟨_, _, he, hf, hg⟩ := ent_facts hT hk (p ⟨k, hk⟩).isLt hsl
          rw [sf_move hk _ hpk hlt hsl] at hs
          obtain ⟨i, j, q, hi, hj, r1, r2, r3, r4, r5, r6, r7⟩ :=
            sf_some hT d (k + 1) _ s h' (by lia) (fix_ent hp hf he hpk) hs
          refine ⟨i, j, q, hi, hj, r1, r2, r3, r4, r5, r6, fun H hH => ?_⟩
          rw [← r7 H hH]
          constructor
          · intro hp'; exact H.mul_mem (H.inv_mem (hH hg)) hp'
          · intro hq; have := H.mul_mem (hH hg) hq; rwa [mul_inv_cancel_left] at this
    · rw [sift_ge (by lia)] at hs; cases hs

theorem insert_some {n : Nat} {G T : List (List Int)} {g : List Int} (hT : Good n G T) (hg : IsP n g)
    {s : Int} {h' : List Int} (hs : siftFrom n T g 0 = some (s, h')) :
    ∃ i j q, ∃ (hi : i < n) (hj : j < n), i < j ∧ s = (i : Int) * n + j + 1 ∧ slot n T i j = [] ∧
        h' = ofPerm q ∧ Fix i q ∧ q ⟨i, hi⟩ = ⟨j, hj⟩ ∧
        ∀ H : Subgroup (Equiv.Perm (Fin n)), gensP n (entries T) ⊆ H → (toPerm n g ∈ H ↔ q ∈ H) := by
  rw [← ofPerm_toPerm hg] at hs
  exact sf_some hT n 0 _ s h' (by lia) (fix_zero _) hs

theorem insertT_some {n : Nat} {T : List (List Int)} {g : List Int} {s : Int} {h' : List Int}
    (hs : siftFrom n T g 0 = some (s, h')) : insertT n T g = T⟦s ↦ h'⟧ := by
  unfold insertT; rw [hs]

theorem insertT_none {n : Nat} {T : List (List Int)} {g : List Int} (hs : siftFrom n T g 0 = none) :
    insertT n T g = T := by
  unfold insertT; rw [hs]

theorem slot_toNat (n i j : Nat) : ((i : Int) * n + j + 1 - 1).toNat = i * n + j := by lia

theorem getD_set_ne {α : Type} (T : List α) {m k : Nat} (x d : α) (h : m ≠ k) :
    (T.set m x).getD k d = T.getD k d := by
  simp [List.getD_eq_getElem?_getD, h]

theorem getD_set_self {α : Type} (T : List α) {m : Nat} (x d : α) (h : m < T.length) :
    (T.set m x).getD m d = x := by
  simp [List.getD_eq_getElem?_getD, h]

theorem mem_set_of_mem {α : Type} {T : List α} {t : α} (ht : t ∈ T) {m : Nat} (x d : α)
    (hm : T.getD m d ≠ t) : t ∈ T.set m x := by
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht
  have hkm : m ≠ k := by
    rintro rfl; apply hm; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  have := List.getElem_mem (show k < (T.set m x).length by rw [List.length_set]; exact hk)
  rwa [List.getElem_set_ne hkm] at this

theorem mem_set_self' {α : Type} (T : List α) {m : Nat} (x : α) (h : m < T.length) : x ∈ T.set m x := by
  have := List.getElem_mem (show m < (T.set m x).length by rw [List.length_set]; exact h)
  rwa [List.getElem_set_self] at this

theorem ofPerm_ne_nil {n : Nat} (q : Equiv.Perm (Fin n)) (h : 0 < n) : ofPerm q ≠ [] := by
  apply List.ne_nil_of_length_pos; rw [ofPerm_length]; exact h

theorem sf_one {n : Nat} (T : List (List Int)) (k : Nat) : Sf n T k 1 := by
  unfold Sf; rw [sf_skip (Nat.le_max_left k n) (fix_one _), sift_ge (Nat.le_max_right k n)]

theorem sf_iff {n : Nat} {T : List (List Int)} {p : Equiv.Perm (Fin n)} {m l : Nat} (hml : m ≤ l)
    (hp : Fix l p) : Sf n T m p ↔ Sf n T l p := by
  unfold Sf; rw [sf_skip hml hp]

theorem inU_fix {n : Nat} {G T : List (List Int)} (hT : Good n G T) {k : Nat} (hk : k < n)
    {u : Equiv.Perm (Fin n)} (hu : InU n T k u) : Fix k u := by
  rcases hu with rfl | ⟨j, hj, hne, rfl⟩
  · exact fix_one _
  · exact (ent_facts hT hk hj hne).2.2.2.1

theorem ent_S {n : Nat} {G T : List (List Int)} (hT : Good n G T) {l j : Nat} (hl : l < n) (hj : j < n)
    (hne : slot n T l j ≠ []) {m : Nat} (hm : m ≤ l) : Fix m (ent n T l j) ∧ Sf n T m (ent n T l j) := by
  have hf := (ent_facts hT hl hj hne).2.2.2.1
  refine ⟨fix_mono hm hf, (sf_iff hm hf).2 ((dec hT hl hf).2 ?_)⟩
  exact ⟨_, 1, Or.inr ⟨j, hj, hne, rfl⟩, fix_one _, sf_one T _, (mul_one _).symm⟩

theorem compl {n : Nat} {G T : List (List Int)} (hT : Good n G T) (hC : Complete n T) {i j i' j' : Nat}
    (hi : i < n) (hj : j < n) (hne : slot n T i j ≠ []) (hi' : i' < n) (hj' : j' < n)
    (hne' : slot n T i' j' ≠ []) : Sf n T 0 (ent n T i j * ent n T i' j') := by
  have b1 : ((i * n + j : Nat) : Int) < ((n * n : Nat) : Int) := by exact_mod_cast slot_lt hi hj
  have b2 : ((i' * n + j' : Nat) : Int) < ((n * n : Nat) : Int) := by exact_mod_cast slot_lt hi' hj'
  push_cast at b1 b2
  have h0 : (0 : Int) ≤ ((i * n : Nat) : Int) := Int.natCast_nonneg _
  have h0' : (0 : Int) ≤ ((i' * n : Nat) : Int) := Int.natCast_nonneg _
  push_cast at h0 h0'
  have := hC ((i : Int) * n + j + 1) ((i' : Int) * n + j' + 1) (by lia) (by lia) (by lia) (by lia)
    hne hne'
  change siftFrom n T (comp (slot n T i j) (slot n T i' j')) 0 = none at this
  rw [← (ent_facts hT hi hj hne).1, ← (ent_facts hT hi' hj' hne').1, comp_ofPerm] at this
  exact this

theorem S_succ {n : Nat} {T : List (List Int)} {k : Nat} {s : Equiv.Perm (Fin n)}
    (h : Fix (k + 1) s ∧ Sf n T (k + 1) s) : Fix k s ∧ Sf n T k s :=
  ⟨fix_mono (Nat.le_succ k) h.1, (sf_iff (Nat.le_succ k) h.1).2 h.2⟩

def Closed (n : Nat) (T : List (List Int)) (k : Nat) : Prop :=
  ∀ a b : Equiv.Perm (Fin n), Fix k a ∧ Sf n T k a → Fix k b ∧ Sf n T k b → Fix k (a * b) ∧ Sf n T k (a * b)

theorem closed_L {n : Nat} {G T : List (List Int)} (hT : Good n G T) (hC : Complete n T) {k : Nat}
    (hk : k < n) (ih : Closed n T (k + 1)) {l j : Nat} (hkl : k ≤ l) (hl : l < n) (hj : j < n)
    (hne : slot n T l j ≠ []) (s : Equiv.Perm (Fin n)) (hs : Fix k s ∧ Sf n T k s) :
    Fix k (ent n T l j * s) ∧ Sf n T k (ent n T l j * s) := by
  obtain ⟨hyf, hys⟩ := ent_S hT hl hj hne hkl
  obtain ⟨u, s', hu, hs'1, hs'2, rfl⟩ := (dec hT hk hs.1).1 hs.2
  rcases hu with rfl | ⟨j', hj', hne', rfl⟩
  · rw [one_mul]
    rcases Nat.eq_or_lt_of_le hkl with rfl | hlt
    · have hf := fix_mul hyf (fix_mono (Nat.le_succ k) hs'1)
      exact ⟨hf, (dec hT hk hf).2 ⟨_, s', Or.inr ⟨j, hj, hne, rfl⟩, hs'1, hs'2, rfl⟩⟩
    · exact S_succ (ih _ _ (ent_S hT hl hj hne hlt) ⟨hs'1, hs'2⟩)
  · obtain ⟨hpf, hps⟩ : Fix k (ent n T l j * ent n T k j') ∧ Sf n T k (ent n T l j * ent n T k j') := by
      have hf := fix_mul hyf (ent_S hT hk hj' hne' (le_refl k)).1
      exact ⟨hf, (sf_iff (Nat.zero_le k) hf).1 (compl hT hC hl hj hne hk hj' hne')⟩
    obtain ⟨u'', s'', hu'', hs''1, hs''2, he⟩ := (dec hT hk hpf).1 hps
    have h2 := ih s'' s' ⟨hs''1, hs''2⟩ ⟨hs'1, hs'2⟩
    have heq : ent n T l j * (ent n T k j' * s') = u'' * (s'' * s') := by
      rw [← mul_assoc, he, mul_assoc]
    have hf := fix_mul (inU_fix hT hk hu'') (fix_mono (Nat.le_succ k) h2.1)
    rw [heq]
    exact ⟨hf, (dec hT hk hf).2 ⟨u'', _, hu'', h2.1, h2.2, rfl⟩⟩

theorem closed_M {n : Nat} {G T : List (List Int)} (hT : Good n G T) (hC : Complete n T) {k : Nat}
    (hk : k < n) (ih : Closed n T (k + 1)) :
    ∀ d m (a : Equiv.Perm (Fin n)), n ≤ m + d → k ≤ m → Fix m a ∧ Sf n T m a →
      ∀ b, Fix k b ∧ Sf n T k b → Fix k (a * b) ∧ Sf n T k (a * b)
  | 0, m, a, hd, _, ha, b, hb => by rw [fix_all ha.1 (by lia), one_mul]; exact hb
  | d + 1, m, a, hd, hkm, ha, b, hb => by
    by_cases hm : m < n
    · obtain ⟨u, a', hu, ha'1, ha'2, rfl⟩ := (dec hT hm ha.1).1 ha.2
      have h1 := closed_M hT hC hk ih d (m + 1) a' (by lia) (by lia) ⟨ha'1, ha'2⟩ b hb
      rw [mul_assoc]
      rcases hu with rfl | ⟨j, hj, hne, rfl⟩
      · rw [one_mul]; exact h1
      · exact closed_L hT hC hk ih hkm hm hj hne _ h1
    · rw [fix_all ha.1 (by lia), one_mul]; exact hb

theorem closed_all {n : Nat} {G T : List (List Int)} (hT : Good n G T) (hC : Complete n T) :
    ∀ d k, n ≤ k + d → Closed n T k
  | 0, k, hd => fun a b ha hb => by rw [fix_all ha.1 (by lia), one_mul]; exact hb
  | d + 1, k, hd => by
    by_cases hk : k < n
    · exact fun a b ha hb =>
        closed_M hT hC hk (closed_all hT hC d (k + 1) (by lia)) n k a (by lia) (le_refl k) ha b hb
    · exact fun a b ha hb => by rw [fix_all ha.1 (by lia), one_mul]; exact hb

theorem fin_inv {n : Nat} {P : Equiv.Perm (Fin n) → Prop} (h1 : P 1) (hm : ∀ a b, P a → P b → P (a * b))
    {x : Equiv.Perm (Fin n)} (hx : P x) : P x⁻¹ := by
  let f : {p // P p} → {p // P p} := fun y => ⟨x * y.1, hm _ _ hx y.2⟩
  have hf : Function.Injective f := by
    intro a b hab
    have := congrArg Subtype.val hab
    exact Subtype.ext (mul_left_cancel this)
  obtain ⟨y, hy⟩ := Finite.injective_iff_surjective.1 hf ⟨1, h1⟩
  have := congrArg Subtype.val hy
  rw [← eq_inv_of_mul_eq_one_right this]
  exact y.2

theorem entries_slot {n : Nat} {G T : List (List Int)} (hT : Good n G T) {t : List Int}
    (ht : t ∈ entries T) : ∃ i j, i < n ∧ j < n ∧ slot n T i j ≠ [] ∧ toPerm n t = ent n T i j := by
  rw [mem_entries] at ht
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem ht.1
  have hkn : k < n * n := hT.1 ▸ hk
  obtain ⟨i, j, hi, hj, e⟩ := slot_of (a := (k : Int) + 1) (n := n) (by lia) (by exact_mod_cast hkn)
  have hs : slot n T i j = T[k] := by rw [slot, ← e, idx_succ_getElem]
  exact ⟨i, j, hi, hj, hs ▸ ht.2, by rw [ent, hs]⟩

theorem S0_iff {n : Nat} {G T : List (List Int)} (hT : Good n G T) (hC : Complete n T)
    (p : Equiv.Perm (Fin n)) : Sf n T 0 p ↔ p ∈ Subgroup.closure (gensP n (entries T)) := by
  constructor
  · exact sf_mem hT _ Subgroup.subset_closure n 0 p (by lia) (fix_zero p)
  · have hcl := closed_all hT hC n 0 (by lia)
    have hm : ∀ a b : Equiv.Perm (Fin n), Sf n T 0 a → Sf n T 0 b → Sf n T 0 (a * b) :=
      fun a b ha hb => (hcl a b ⟨fix_zero a, ha⟩ ⟨fix_zero b, hb⟩).2
    let H : Subgroup (Equiv.Perm (Fin n)) :=
      { carrier := {p | Sf n T 0 p}
        mul_mem' := fun ha hb => hm _ _ ha hb
        one_mem' := sf_one T 0
        inv_mem' := fun hx => fin_inv (sf_one T 0) hm hx }
    have hle : Subgroup.closure (gensP n (entries T)) ≤ H := by
      rw [Subgroup.closure_le]
      rintro _ ⟨t, ht, rfl⟩
      obtain ⟨i, j, hi, hj, hne, e⟩ := entries_slot hT ht
      show Sf n T 0 (toPerm n t)
      rw [e]; exact (ent_S hT hi hj hne (Nat.zero_le i)).2
    exact fun h => hle h

open Classical in
def SF (n : Nat) (T : List (List Int)) (k : Nat) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (fun p => Fix k p ∧ Sf n T k p)

theorem mem_SF {n : Nat} {T : List (List Int)} {k : Nat} {p : Equiv.Perm (Fin n)} :
    p ∈ SF n T k ↔ Fix k p ∧ Sf n T k p := by
  unfold SF; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

def uj (n : Nat) (T : List (List Int)) (k j : Nat) : Equiv.Perm (Fin n) := if j = k then 1 else ent n T k j

theorem slot_diag {n : Nat} {G T : List (List Int)} (hT : Good n G T) {k : Nat} (hk : k < n) :
    slot n T k k = [] := by
  by_contra h; have := (ent_facts hT hk hk h).2.1; lia

theorem natcard_eq {n : Nat} (H : Subgroup (Equiv.Perm (Fin n))) (s : Finset (Equiv.Perm (Fin n)))
    (h : ∀ p, p ∈ s ↔ p ∈ H) : Nat.card H = s.card := by
  rw [← Nat.card_eq_finsetCard]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun p => (h p).symm))

theorem card_fiber {n : Nat} {G T : List (List Int)} (hT : Good n G T) {k : Nat} (hk : k < n) {j : Nat}
    (hj : j < n) (hjk : j = k ∨ slot n T k j ≠ []) :
    ((SF n T k).filter (fun p => (p ⟨k, hk⟩ : Nat) = j)).card = (SF n T (k + 1)).card := by
  have hU : InU n T k (uj n T k j) ∧ uj n T k j ⟨k, hk⟩ = ⟨j, hj⟩ := by
    by_cases e : j = k
    · subst e; unfold uj; rw [ite_eq_left rfl]; exact ⟨Or.inl rfl, rfl⟩
    · have hne := hjk.resolve_left e
      unfold uj; rw [ite_eq_right e]
      exact ⟨Or.inr ⟨j, hj, hne, rfl⟩, (ent_facts hT hk hj hne).2.2.1⟩
  have huniq : ∀ u, InU n T k u → u ⟨k, hk⟩ = ⟨j, hj⟩ → u = uj n T k j := by
    rintro u (rfl | ⟨j', hj', hne', rfl⟩) hu
    · have hjk' : j = k := (congrArg Fin.val hu).symm
      unfold uj; rw [ite_eq_left hjk']
    · obtain ⟨_, hkj, he, _⟩ := ent_facts hT hk hj' hne'
      rw [he] at hu
      have hjj : j' = j := congrArg Fin.val hu
      subst hjj
      unfold uj; rw [ite_eq_right (by lia)]
  apply Finset.card_bij' (fun p _ => (uj n T k j)⁻¹ * p) (fun s _ => uj n T k j * s)
  · intro p hp
    rw [Finset.mem_filter, mem_SF] at hp
    rw [mem_SF]
    obtain ⟨u, s, hu, hs1, hs2, rfl⟩ := (dec hT hk hp.1.1).1 hp.1.2
    have hu' : u ⟨k, hk⟩ = ⟨j, hj⟩ := by
      apply Fin.ext
      show (u ⟨k, hk⟩ : Nat) = j
      rw [← hp.2, Equiv.Perm.mul_apply, hs1 ⟨k, hk⟩ (Nat.lt_succ_self k)]
    rw [huniq u hu hu', inv_mul_cancel_left]
    exact ⟨hs1, hs2⟩
  · intro s hs
    rw [mem_SF] at hs
    rw [Finset.mem_filter, mem_SF]
    have hf := fix_mul (inU_fix hT hk hU.1) (fix_mono (Nat.le_succ k) hs.1)
    refine ⟨⟨hf, (dec hT hk hf).2 ⟨_, s, hU.1, hs.1, hs.2, rfl⟩⟩, ?_⟩
    rw [Equiv.Perm.mul_apply, hs.1 ⟨k, hk⟩ (Nat.lt_succ_self k), hU.2]
  · intro p _; exact mul_inv_cancel_left _ _
  · intro s _; exact inv_mul_cancel_left _ _

theorem bind_pure_cast (l : List Nat) :
    (@bind List _ Nat Int l fun a => (pure ((a : Nat) : Int) : List Int)) = l.map (fun a : Nat => (a : Int)) := by
  induction l with
  | nil => rfl
  | cons a l ih => exact congrArg (List.cons (a : Int)) ih

theorem levelCount_eq (n : Nat) (T : List (List Int)) (k : Nat) :
    levelCount n T k = ((Finset.range n).filter (fun j => slot n T k j ≠ [])).card := by
  unfold levelCount
  show _ = (List.filter _ (List.range n)).length
  rw [bind_pure_cast, List.filter_map, List.length_map]
  rfl

theorem card_step {n : Nat} {G T : List (List Int)} (hT : Good n G T) {k : Nat} (hk : k < n) :
    (SF n T k).card = (levelCount n T k + 1) * (SF n T (k + 1)).card := by
  have hmaps : Set.MapsTo (fun p : Equiv.Perm (Fin n) => (p ⟨k, hk⟩ : Nat)) (SF n T k)
      ((Finset.range n).filter (fun j => j = k ∨ slot n T k j ≠ [])) := by
    intro p hp
    rw [Finset.mem_coe, mem_SF] at hp
    rw [Finset.mem_coe, Finset.mem_filter, Finset.mem_range]
    refine ⟨(p ⟨k, hk⟩).isLt, ?_⟩
    rcases Nat.eq_or_lt_of_le (fix_ge hp.1 hk) with he | hlt
    · exact Or.inl he.symm
    · refine Or.inr fun hs => ?_
      have := hp.2; unfold Sf at this
      rw [sf_empty hk _ rfl hlt hs] at this; cases this
  rw [Finset.card_eq_sum_card_fiberwise hmaps]
  have hs : ∀ j ∈ (Finset.range n).filter (fun j => j = k ∨ slot n T k j ≠ []),
      ((SF n T k).filter (fun p => (p ⟨k, hk⟩ : Nat) = j)).card = (SF n T (k + 1)).card := by
    intro j hj
    rw [Finset.mem_filter, Finset.mem_range] at hj
    exact card_fiber hT hk hj.1 hj.2
  rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul]
  congr 1
  have e : (Finset.range n).filter (fun j => j = k ∨ slot n T k j ≠ []) =
      insert k ((Finset.range n).filter (fun j => slot n T k j ≠ [])) := by
    ext j
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_range]
    constructor
    · rintro ⟨h1, h2 | h2⟩
      · exact Or.inl h2
      · exact Or.inr ⟨h1, h2⟩
    · rintro (h | h)
      · exact ⟨h ▸ hk, Or.inl h⟩
      · exact ⟨h.1, Or.inr h.2⟩
  rw [e, Finset.card_insert_of_notMem, levelCount_eq]
  · rw [Finset.mem_filter]; exact fun h => h.2 (slot_diag hT hk)

theorem card_SF_ge {n : Nat} (T : List (List Int)) {k : Nat} (hk : n ≤ k) : (SF n T k).card = 1 :=
  Finset.card_eq_one.2 ⟨1, Finset.ext fun p => by
    rw [mem_SF, Finset.mem_singleton]
    exact ⟨fun h => fix_all h.1 hk, fun h => h ▸ ⟨fix_one _, sf_one T k⟩⟩⟩

theorem card_prod {n : Nat} {G T : List (List Int)} (hT : Good n G T) :
    ∀ d k, k + d = n →
      ((SF n T k).card : Int) = ((List.range d).map (fun m => (levelCount n T (k + m) : Int) + 1)).prod
  | 0, k, h => by rw [card_SF_ge T (by lia)]; rfl
  | d + 1, k, h => by
    have e : (fun m => (levelCount n T (k + m) : Int) + 1) ∘ Nat.succ =
        (fun m => (levelCount n T (k + 1 + m) : Int) + 1) := by
      funext m; simp only [Function.comp, Nat.succ_eq_add_one]; rw [show k + (m + 1) = k + 1 + m by lia]
    rw [List.range_succ_eq_map, List.map_cons, List.prod_cons, List.map_map, e,
      ← card_prod hT d (k + 1) (by lia), card_step hT (by lia)]
    push_cast; rfl

def Rp (n : Nat) (G : List (List Int)) : Nat → Equiv.Perm (Fin n) → Prop
  | 0, x => x = 1
  | d + 1, x => x = 1 ∨ ∃ s ∈ gensP n G, ∃ y, Rp n G d y ∧ x = y * s

theorem reach_perm {n : Nat} {G : List (List Int)} (hG : ∀ g ∈ G, IsP n g) {p : List Int} (hp : IsP n p) :
    ∀ d g, IsP n g → (reach G g p d ↔ ∃ x, Rp n G d x ∧ toPerm n p = x * toPerm n g)
  | 0, g, hg => by
    simp only [reach, Rp]
    constructor
    · rintro rfl; exact ⟨1, rfl, (one_mul _).symm⟩
    · rintro ⟨x, rfl, h⟩; rw [one_mul] at h; rw [← ofPerm_toPerm hg, ← ofPerm_toPerm hp, h]
  | d + 1, g, hg => by
    simp only [reach, Rp]
    constructor
    · rintro (rfl | ⟨s, hs, hr⟩)
      · exact ⟨1, Or.inl rfl, (one_mul _).symm⟩
      · obtain ⟨x, hx, e⟩ := (reach_perm hG hp d (comp s g) (isP_comp (hG s hs) hg)).1 hr
        rw [toPerm_comp (hG s hs) hg] at e
        exact ⟨x * toPerm n s, Or.inr ⟨_, ⟨s, hs, rfl⟩, x, hx, rfl⟩, by rw [e, mul_assoc]⟩
    · rintro ⟨x, rfl | ⟨_, ⟨s, hs, rfl⟩, y, hy, rfl⟩, e⟩
      · left; rw [one_mul] at e; rw [← ofPerm_toPerm hg, ← ofPerm_toPerm hp, e]
      · right
        refine ⟨s, hs, (reach_perm hG hp d (comp s g) (isP_comp (hG s hs) hg)).2 ⟨y, hy, ?_⟩⟩
        rw [toPerm_comp (hG s hs) hg, e, mul_assoc]

theorem rp_mono1 {n : Nat} {G : List (List Int)} : ∀ {d : Nat} {x : Equiv.Perm (Fin n)}, Rp n G d x → Rp n G (d + 1) x
  | 0, _, h => Or.inl h
  | _ + 1, _, h => by
    rcases h with h | ⟨s, hs, y, hy, rfl⟩
    · exact Or.inl h
    · exact Or.inr ⟨s, hs, y, rp_mono1 hy, rfl⟩

theorem rp_mono {n : Nat} {G : List (List Int)} {a b : Nat} (hab : a ≤ b) {x : Equiv.Perm (Fin n)}
    (hx : Rp n G a x) : Rp n G b x := by
  induction b, hab using Nat.le_induction with
  | base => exact hx
  | succ b _ ih => exact rp_mono1 ih

theorem rp_mul {n : Nat} {G : List (List Int)} {a : Nat} {x : Equiv.Perm (Fin n)} (hx : Rp n G a x) :
    ∀ b (y : Equiv.Perm (Fin n)), Rp n G b y → Rp n G (a + b) (x * y)
  | 0, y, hy => by
    have hy' : y = 1 := hy
    rw [hy', mul_one]; exact hx
  | b + 1, y, hy => by
    rcases hy with rfl | ⟨s, hs, y', hy', rfl⟩
    · rw [mul_one]; exact rp_mono (by lia) hx
    · exact Or.inr ⟨s, hs, x * y', rp_mul hx b y' hy', (mul_assoc _ _ _).symm⟩

theorem rp_mem {n : Nat} {G : List (List Int)} :
    ∀ {d : Nat} {x : Equiv.Perm (Fin n)}, Rp n G d x → x ∈ Subgroup.closure (gensP n G)
  | 0, x, h => by
    have h' : x = 1 := h
    rw [h']; exact Subgroup.one_mem _
  | _ + 1, _, h => by
    rcases h with rfl | ⟨s, hs, y, hy, rfl⟩
    · exact Subgroup.one_mem _
    · exact Subgroup.mul_mem _ (rp_mem hy) (Subgroup.subset_closure hs)

theorem closure_rp {n : Nat} {G : List (List Int)} {x : Equiv.Perm (Fin n)}
    (hx : x ∈ Subgroup.closure (gensP n G)) : ∃ d, Rp n G d x := by
  have hm : ∀ a b : Equiv.Perm (Fin n), (∃ d, Rp n G d a) → (∃ d, Rp n G d b) → ∃ d, Rp n G d (a * b) :=
    fun a b ⟨d, hd⟩ ⟨e, he⟩ => ⟨d + e, rp_mul hd e b he⟩
  have h1 : ∃ d, Rp n G d (1 : Equiv.Perm (Fin n)) := ⟨0, rfl⟩
  let H : Subgroup (Equiv.Perm (Fin n)) :=
    { carrier := {x | ∃ d, Rp n G d x}
      mul_mem' := fun ha hb => hm _ _ ha hb
      one_mem' := h1
      inv_mem' := fun hx => fin_inv h1 hm hx }
  have hle : Subgroup.closure (gensP n G) ≤ H := by
    rw [Subgroup.closure_le]
    intro s hs
    exact ⟨1, Or.inr ⟨s, hs, 1, rfl, (one_mul s).symm⟩⟩
  exact hle hx

theorem rp_stab {n : Nat} {G : List (List Int)} {d : Nat} (h : ∀ x : Equiv.Perm (Fin n), Rp n G (d + 1) x → Rp n G d x) :
    ∀ e, d ≤ e → ∀ x : Equiv.Perm (Fin n), Rp n G e x → Rp n G d x := by
  have step : ∀ e, d ≤ e → ∀ x : Equiv.Perm (Fin n), Rp n G (e + 1) x → Rp n G e x := by
    intro e hde
    induction e, hde using Nat.le_induction with
    | base => exact h
    | succ e _ ih =>
      rintro x (rfl | ⟨s, hs, y, hy, rfl⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨s, hs, y, ih y hy, rfl⟩
  intro e hde
  induction e, hde using Nat.le_induction with
  | base => exact fun _ hx => hx
  | succ e hde ih => exact fun x hx => ih x (step e hde x hx)

open Classical in
def RF (n : Nat) (G : List (List Int)) (d : Nat) : Finset (Equiv.Perm (Fin n)) := Finset.univ.filter (Rp n G d)

theorem mem_RF {n : Nat} {G : List (List Int)} {d : Nat} {x : Equiv.Perm (Fin n)} : x ∈ RF n G d ↔ Rp n G d x := by
  unfold RF; simp only [Finset.mem_filter, Finset.mem_univ, true_and]

theorem rf_grow {n : Nat} {G : List (List Int)} :
    ∀ d, (∀ d' < d, ¬ ∀ x : Equiv.Perm (Fin n), Rp n G (d' + 1) x → Rp n G d' x) → d + 1 ≤ (RF n G d).card
  | 0, _ => Finset.card_pos.2 ⟨1, mem_RF.2 rfl⟩
  | d + 1, h => by
    have h1 := rf_grow d (fun d' hd' => h d' (by lia))
    have hss : RF n G d ⊂ RF n G (d + 1) :=
      ⟨fun x hx => mem_RF.2 (rp_mono1 (mem_RF.1 hx)),
        fun hsub => h d (by lia) (fun x hx => mem_RF.1 (hsub (mem_RF.2 hx)))⟩
    have h2 := Finset.card_lt_card hss
    lia

theorem rp_fact {n : Nat} {G : List (List Int)} {e : Nat} {x : Equiv.Perm (Fin n)} (hx : Rp n G e x) :
    Rp n G n.factorial x := by
  by_cases hex : ∃ d' < n.factorial, ∀ x : Equiv.Perm (Fin n), Rp n G (d' + 1) x → Rp n G d' x
  · obtain ⟨d', hd', hst⟩ := hex
    by_cases he : e ≤ n.factorial
    · exact rp_mono he hx
    · exact rp_mono hd'.le (rp_stab hst e (by lia) x hx)
  · exfalso
    have h1 := rf_grow (n := n) (G := G) n.factorial (fun d' hd' h => hex ⟨d', hd', h⟩)
    have h2 := Finset.card_le_univ (RF n G n.factorial)
    rw [Fintype.card_perm, Fintype.card_fin] at h2
    lia

theorem list_sum_range (g : Nat → Int) : ∀ N, ((List.range N).map g).sum = ∑ k ∈ Finset.range N, g k
  | 0 => by simp
  | N + 1 => by rw [List.sum_range_succ, Finset.sum_range_succ, list_sum_range g N]

theorem decode_eq (n : Nat) (c : Fin (n ^ n)) :
    decode n ((c : Nat) : Int) = List.ofFn (fun i => ((finFunctionFinEquiv.symm c i : Nat) : Int) + 1) := by
  apply List.ext_getElem (by simp [decode, irange])
  intro k h1 h2
  have hk : k < n := by simpa using h2
  simp only [decode, irange, List.getElem_map, List.getElem_range, List.getElem_ofFn,
    finFunctionFinEquiv_symm_apply_val]
  rw [show ((1 : Int) + (k : Int) - 1).toNat = k by lia]
  rw [Int.fdiv_eq_ediv, ite_eq_left (Or.inl (by rw [← Int.natCast_pow]; exact Int.natCast_nonneg _)), Int.sub_zero,
    Int.fmod_eq_emod, ite_eq_left (Or.inl (Int.natCast_nonneg n)), Int.add_zero]
  push_cast
  rfl

def Lf {n : Nat} (φ : Fin n → Fin n) : List Int := List.ofFn (fun i => ((φ i : Nat) : Int) + 1)

theorem card_funs {n : Nat} (G : List (List Int)) [DecidablePred (fun φ : Fin n → Fin n => IsP n (Lf φ) ∧ InClosure n G (Lf φ))] :
    (Finset.univ.filter (fun φ : Fin n → Fin n => IsP n (Lf φ) ∧ InClosure n G (Lf φ))).card =
      Nat.card (Subgroup.closure (gensP n G)) := by
  classical
  rw [natcard_eq _ (Finset.univ.filter (fun p => p ∈ Subgroup.closure (gensP n G)))
    (fun p => by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  apply Finset.card_bij' (fun φ _ => toPerm n (Lf φ)) (fun σ _ => ⇑σ)
  · intro φ hφ
    rw [Finset.mem_filter] at hφ
    exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hφ.2.2⟩
  · intro σ hσ
    rw [Finset.mem_filter] at hσ
    refine Finset.mem_filter.2 ⟨Finset.mem_univ _, isP_ofPerm σ, ?_⟩
    show toPerm n (ofPerm σ) ∈ _
    rw [toPerm_ofPerm]; exact hσ.2
  · intro φ hφ
    rw [Finset.mem_filter] at hφ
    funext i
    apply Fin.ext
    have e : (Lf φ)⟦(i : Int) + 1⟧ = ((φ i : Nat) : Int) + 1 := by
      rw [Lf, idx_succ_getElem _ (by rw [List.length_ofFn]; exact i.isLt), List.getElem_ofFn]
    have := toPerm_val hφ.2.1 i
    rw [e] at this
    lia
  · intro σ _
    exact toPerm_ofPerm σ

theorem isP_ident (n : Nat) : IsP n (ident n) := by
  rw [ident_eq]; exact isP_ofPerm _

theorem isP_inv {n : Nat} {t : List Int} (ht : IsP n t) : IsP n (inv n t) := by
  have _ := ht; exact isP_ofPerm _

theorem inv_unique {n : Nat} {t r : List Int} (ht : IsP n t) (hl : r.length = n)
    (hr : ∀ i : Int, 1 ≤ i → i ≤ n → r⟦t⟦i⟧⟧ = i) : r = inv n t := by
  rw [inv_eq]
  apply List.ext_getElem (by rw [hl, ofPerm_length])
  intro k h1 h2
  have hk : k < n := hl ▸ h1
  rw [ofPerm_get, ← idx_succ_getElem _ h1]
  have e1 := toPerm_val ht ((toPerm n t)⁻¹ ⟨k, hk⟩)
  rw [show toPerm n t ((toPerm n t)⁻¹ ⟨k, hk⟩) = ⟨k, hk⟩ from (toPerm n t).apply_symm_apply _] at e1
  have e2 := hr (((((toPerm n t)⁻¹ ⟨k, hk⟩ : Fin n) : Nat) : Int) + 1) (by lia)
    (by have := ((toPerm n t)⁻¹ ⟨k, hk⟩).isLt; lia)
  rw [← e1] at e2
  exact e2

theorem closure_comp {n : Nat} {G : List (List Int)} {a b : List Int} (ha : IsP n a) (hb : IsP n b)
    (ca : InClosure n G a) (cb : InClosure n G b) : InClosure n G (comp a b) := by
  unfold InClosure; rw [toPerm_comp ha hb]; exact Subgroup.mul_mem _ ca cb

theorem closure_gen {n : Nat} {G : List (List Int)} {g : List Int} (hg : g ∈ G) :
    InClosure n G g := Subgroup.subset_closure ⟨g, hg, rfl⟩

theorem good_init (n : Nat) (G : List (List Int)) : Good n G (List.replicate (n * n) []) := by
  refine ⟨List.length_replicate, fun i j _ _ => Or.inl ?_⟩
  rw [idx, List.getD_eq_getElem?_getD, List.getElem?_replicate]; split <;> rfl

theorem good_insert {n : Nat} {G T : List (List Int)} {g : List Int} (hT : Good n G T)
    (hg : IsP n g) (cg : InClosure n G g) : Good n G (insertT n T g) := by
  rcases hsf : siftFrom n T g 0 with _ | ⟨s, h'⟩
  · rw [insertT_none hsf]; exact hT
  · obtain ⟨i, j, q, hi, hj, hij, rfl, hsl, rfl, hq, hqi, hH⟩ := insert_some hT hg hsf
    rw [insertT_some hsf, iset, slot_toNat]
    refine ⟨by rw [List.length_set, hT.1], fun i' j' hi' hj' => ?_⟩
    show slot n _ i' j' = [] ∨ Entry n G i' j' (slot n _ i' j')
    rw [slot_eq]
    by_cases e : i * n + j = i' * n + j'
    · obtain ⟨rfl, rfl⟩ := slot_inj hj hj' e
      rw [getD_set_self _ _ _ (by rw [hT.1]; exact slot_lt hi hj)]
      refine Or.inr ⟨isP_ofPerm q, by lia, by rw [ofPerm_at q hi, hqi], fun m hm => ?_, ?_⟩
      · rw [ofPerm_at q (by lia), hq ⟨m, by lia⟩ hm]
      · unfold InClosure; rw [toPerm_ofPerm]; exact (hH _ (gens_le hT)).1 cg
    · rw [getD_set_ne _ _ _ e, ← slot_eq]
      exact hT.2 i' j' hi' hj'

theorem insert_keeps {n : Nat} {G T : List (List Int)} {g : List Int} (hT : Good n G T)
    (hg : IsP n g) {s : Int} (hs : T⟦s⟧ ≠ []) : (insertT n T g)⟦s⟧ = T⟦s⟧ := by
  rcases hsf : siftFrom n T g 0 with _ | ⟨s', h'⟩
  · rw [insertT_none hsf]
  · obtain ⟨i, j, q, hi, hj, hij, rfl, hsl, rfl, -⟩ := insert_some hT hg hsf
    rw [insertT_some hsf, iset, slot_toNat, idx, idx, getD_set_ne]
    intro e
    apply hs
    rw [idx, ← e]; show T.getD (i * n + j) [] = []; rw [← slot_eq]; exact hsl

theorem insert_covers {n : Nat} {G T : List (List Int)} {g : List Int} (hT : Good n G T)
    (hg : IsP n g) :
    toPerm n g ∈ Subgroup.closure (gensP n (entries (insertT n T g))) ∧
      Subgroup.closure (gensP n (entries T)) ≤ Subgroup.closure (gensP n (entries (insertT n T g))) := by
  rcases hsf : siftFrom n T g 0 with _ | ⟨s', h'⟩
  · rw [insertT_none hsf]
    refine ⟨?_, le_rfl⟩
    rw [← ofPerm_toPerm hg] at hsf
    exact sf_mem hT _ Subgroup.subset_closure n 0 _ (by lia) (fix_zero _) hsf
  · obtain ⟨i, j, q, hi, hj, hij, rfl, hsl, rfl, -, -, hH⟩ := insert_some hT hg hsf
    rw [insertT_some hsf, iset, slot_toNat]
    have hlt : i * n + j < T.length := by rw [hT.1]; exact slot_lt hi hj
    have hsub : gensP n (entries T) ⊆ gensP n (entries (T.set (i * n + j) (ofPerm q))) := by
      rintro _ ⟨t, ht, rfl⟩
      refine ⟨t, ?_, rfl⟩
      rw [mem_entries] at ht ⊢
      refine ⟨mem_set_of_mem ht.1 _ [] ?_, ht.2⟩
      rw [← slot_eq, hsl]; exact fun h => ht.2 h.symm
    have hq : q ∈ Subgroup.closure (gensP n (entries (T.set (i * n + j) (ofPerm q)))) :=
      Subgroup.subset_closure ⟨ofPerm q, mem_entries.2 ⟨mem_set_self' _ _ hlt, ofPerm_ne_nil q (by lia)⟩,
        toPerm_ofPerm q⟩
    exact ⟨(hH _ (hsub.trans Subgroup.subset_closure)).2 hq, Subgroup.closure_mono hsub⟩

theorem insert_empties {n : Nat} {G T : List (List Int)} {g : List Int} (hT : Good n G T)
    (hg : IsP n g) (hs : (siftFrom n T g 0).isSome) : empties (insertT n T g) < empties T := by
  obtain ⟨⟨s', h'⟩, hsf⟩ := Option.isSome_iff_exists.1 hs
  obtain ⟨i, j, q, hi, hj, hij, rfl, hsl, rfl, -⟩ := insert_some hT hg hsf
  rw [insertT_some hsf, iset, slot_toNat]
  have hlt : i * n + j < T.length := by rw [hT.1]; exact slot_lt hi hj
  have h1 : T[i * n + j] = [] := by
    rw [slot_eq, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt] at hsl; exact hsl
  have h2 := ofPerm_ne_nil q (by lia)
  have h3 : 0 < T.countP (fun t => t = []) := List.countP_pos_iff.2 ⟨_, List.getElem_mem hlt, by simp [h1]⟩
  unfold empties
  rw [List.countP_set hlt]
  simp only [h1, h2, decide_true, decide_false, ite_true]
  simp only [Bool.false_eq_true, ite_false]
  lia

theorem final_closure {n : Nat} {G T : List (List Int)} (hT : Good n G T) (hc : Cov n G T) :
    Subgroup.closure (gensP n (entries T)) = Subgroup.closure (gensP n G) :=
  le_antisymm ((Subgroup.closure_le _).2 (gens_le hT))
    ((Subgroup.closure_le _).2 (by rintro _ ⟨g, hg, rfl⟩; exact hc g hg))

theorem final_mem {n : Nat} {G T : List (List Int)} (hT : Good n G T) (hc : Cov n G T)
    (hC : Complete n T) {p : List Int} (hp : IsP n p) :
    siftFrom n T p 0 = none ↔ InClosure n G p := by
  rw [InClosure, ← final_closure hT hc, ← S0_iff hT hC, Sf, ofPerm_toPerm hp]

theorem final_order {n : Nat} {G T : List (List Int)} (hT : Good n G T) (hc : Cov n G T)
    (hC : Complete n T) :
    ((List.range n).map (fun i => ((levelCount n T i : Int) + 1))).prod =
      (Nat.card (Subgroup.closure (gensP n G)) : Int) := by
  have h1 := card_prod hT n 0 (by lia)
  simp only [Nat.zero_add] at h1
  rw [← h1, ← final_closure hT hc, natcard_eq _ (SF n T 0)]
  intro p
  rw [mem_SF, ← S0_iff hT hC]
  exact ⟨fun h => h.2, fun h => ⟨fix_zero p, h⟩⟩

theorem reach_iff {n : Nat} {G : List (List Int)} (hG : ∀ g ∈ G, IsP n g) {p : List Int}
    (hp : IsP n p) : reach G (ident n) p n.factorial ↔ InClosure n G p := by
  rw [reach_perm hG hp _ _ (isP_ident n), ident_eq, toPerm_ofPerm, InClosure]
  constructor
  · rintro ⟨x, hx, e⟩
    rw [mul_one] at e; rw [e]; exact rp_mem hx
  · intro h
    obtain ⟨d, hd⟩ := closure_rp h
    exact ⟨_, rp_fact hd, (mul_one _).symm⟩

theorem count_closure (n : Nat) (G : List (List Int)) (hG : ∀ g ∈ G, IsP n g)
    (C : Int → Prop) [DecidablePred C]
    (hC : ∀ c : Int, 0 ≤ c → c < (n : Int) ^ n →
      (C c ↔ IsP n (decode n c) ∧ InClosure n G (decode n c))) :
    ((irange 0 ((n : Int) ^ n - 1)).map (fun c => if C c then (1 : Int) else 0)).sum =
      (Nat.card (Subgroup.closure (gensP n G)) : Int) := by
  classical
  have _ := hG
  have hN : ((n : Int) ^ n - 1 - 0 + 1).toNat = n ^ n := by rw [← Int.natCast_pow]; lia
  rw [irange, hN, List.map_map, list_sum_range, Finset.sum_range, ← Equiv.sum_comp finFunctionFinEquiv]
  have key : ∀ φ : Fin n → Fin n,
      ((fun c => if C c then (1 : Int) else 0) ∘ fun k : Nat => (0 : Int) + (k : Int))
        ((finFunctionFinEquiv φ : Fin (n ^ n)) : Nat) =
        if IsP n (Lf φ) ∧ InClosure n G (Lf φ) then 1 else 0 := by
    intro φ
    have hb : (((finFunctionFinEquiv φ : Fin (n ^ n)) : Nat) : Int) < (n : Int) ^ n := by
      rw [← Int.natCast_pow]; exact_mod_cast (finFunctionFinEquiv φ).isLt
    have hc := hC _ (Int.natCast_nonneg _) hb
    rw [decode_eq, Equiv.symm_apply_apply] at hc
    simp only [Function.comp_apply, Int.zero_add]
    exact if_congr hc rfl rfl
  rw [Finset.sum_congr rfl (fun φ _ => key φ), Finset.sum_boole, card_funs]

end SSMath

end
