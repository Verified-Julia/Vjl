/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import SchreierSims.Invariants

open SchreierSims.Specs renaming compose → specCompose
open SchreierSims.Specs renaming decode → specDecode
open SchreierSims.Specs.decode renaming ok → specDecodeDefined
open SchreierSims.Specs renaming group_size → specGroupSize
open SchreierSims.Specs.group_size renaming ok → specGroupSizeDefined
open SchreierSims.Specs renaming in_group.value → specInGroupValue, in_group → specInGroup
open SchreierSims.Specs.in_group renaming f → specInGroupFalse
open SchreierSims.Specs renaming in_group.value.ok → specInGroupValueDefined
open SchreierSims.Specs renaming isperm_of → specIspermOf
open SchreierSims.Specs renaming perms → specPerms
open SchreierSims.Specs renaming reaches.value → specReaches
open SchreierSims.Specs renaming reaches.value.ok → specReachesDefined

open Vjl Vjl.Logic SSMath

namespace SchreierSims

theorem perms_nat (m : Nat) : specPerms (m : Int) = (m.factorial : Int) := by
  induction m with
  | zero => rw [specPerms]; simp
  | succ m ih =>
    rw [specPerms]
    split
    · have : m = 0 := by lia
      subst this
      simp
    · have h : ((m + 1 : Nat) : Int) - 1 = (m : Int) := by lia
      rw [h, ih, Nat.factorial_succ]
      push_cast
      rfl

theorem map_comp (a g : List Int) : specCompose a g = comp a g := by
  have h := congrArg (List.map (fun x => a⟦x⟧)) (map_eachindex_self g)
  rw [List.map_map] at h
  exact h

theorem least {P : Int → Prop} {a b : Int} (h : ∃ i ∈ irange a b, P i) :
    ∃ i ∈ irange a b, P i ∧ ∀ j ∈ irange a b, j < i → ¬ P j := by
  classical
  have hex : ∃ k : Nat, a + (k : Int) ∈ irange a b ∧ P (a + k) := by
    obtain ⟨i, hi, hp⟩ := h
    refine ⟨(i - a).toNat, ?_⟩
    have : a + ((i - a).toNat : Int) = i := by rw [mem_irange] at hi; lia
    rw [this]
    exact ⟨hi, hp⟩
  obtain ⟨hm, hp⟩ := Nat.find_spec hex
  refine ⟨_, hm, hp, fun j hj hlt hpj => ?_⟩
  have hj' := hj
  rw [mem_irange] at hj'
  have hk : (j - a).toNat < Nat.find hex := by lia
  apply Nat.find_min hex hk
  have : a + ((j - a).toNat : Int) = j := by lia
  rw [this]
  exact ⟨hj, hpj⟩

theorem mem_idx {G : List (List Int)} {s : List Int} (hs : s ∈ G) :
    ∃ k ∈ irange 1 (G.length : Int), G⟦k⟧ = s := by
  obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hs
  exact ⟨(j : Int) + 1, by rw [mem_irange]; lia, idx_succ_getElem _ hj⟩

theorem inb_of {n : Nat} {s g : List Int} (hs : IsP n s) (hg : IsP n g) :
    ∀ i ∈ irange 1 (g.length : Int), 1 ≤ g⟦i⟧ ∧ g⟦i⟧ ≤ (s.length : Int) := by
  intro i hi
  rw [mem_irange] at hi
  have h := hg.2.1 i hi.1 (by rw [hg.1] at hi; exact hi.2)
  rw [hs.1]
  exact h

theorem reaches_bridge {n : Nat} {G : List (List Int)} (hG : ∀ g ∈ G, IsP n g) {g t : List Int}
    (hg : IsP n g) (d : Int) :
    specReachesDefined G g t d = true ∧ (specReaches G g t d = true ↔ reach G g t d.toNat) := by
  generalize hN : d.toNat = N
  induction N generalizing g d with
  | zero =>
    have hd : ¬ d > 0 := by lia
    rw [specReachesDefined, specReaches]
    simp only [decide_eq_true_eq, reach]
    exact ⟨fun _ h => absurd h hd, fun h => h.elim id fun h => (h.2 hd).elim, Or.inl⟩
  | succ N ih =>
    have hd : d > 0 := by lia
    have hN' : (d - 1).toNat = N := by lia
    have IH : ∀ k ∈ irange 1 (G.length : Int),
        specReachesDefined G (comp G⟦k⟧ g) t (d - 1) = true ∧
          (specReaches G (comp G⟦k⟧ g) t (d - 1) = true ↔ reach G (comp G⟦k⟧ g) t N) :=
      fun k hk => ih (isP_comp (hG _ (idx_mem (mem_irange.mp hk).1 (mem_irange.mp hk).2)) hg) (d - 1) hN'
    rw [specReachesDefined, specReaches]
    simp only [decide_eq_true_eq, map_comp, reach]
    refine ⟨fun _ _ k hk _ => ⟨inb_of (hG _ (idx_mem (mem_irange.mp hk).1 (mem_irange.mp hk).2)) hg, (IH k hk).1⟩, ?_⟩
    constructor
    · rintro (h | ⟨h, -⟩)
      · exact Or.inl h
      · obtain ⟨k, hk, ⟨-, -, hr⟩, -⟩ := h hd
        exact Or.inr ⟨_, idx_mem (mem_irange.mp hk).1 (mem_irange.mp hk).2, (IH k hk).2.mp hr⟩
    · rintro (h | ⟨s, hs, hr⟩)
      · exact Or.inl h
      · refine Or.inr ⟨fun _ => ?_, fun h => (h hd).elim⟩
        obtain ⟨k, hk, rfl⟩ := mem_idx hs
        obtain ⟨k, hk, hp, hmin⟩ := least (P := fun k => specReaches G (comp G⟦k⟧ g) t (d - 1) = true)
          ⟨k, hk, (IH k hk).2.mpr hr⟩
        refine ⟨k, hk, ⟨inb_of (hG _ (idx_mem (mem_irange.mp hk).1 (mem_irange.mp hk).2)) hg, (IH k hk).1, hp⟩, fun j hj hlt => ?_⟩
        exact ⟨inb_of (hG _ (idx_mem (mem_irange.mp hj).1 (mem_irange.mp hj).2)) hg, (IH j hj).1, by simpa using hmin j hj hlt⟩

theorem rawP_nat (m : Nat) (t : List Int) : specIspermOf t (m : Int) ↔ IsP m t := by
  unfold specIspermOf IsP
  simp only [mem_irange]
  constructor
  · rintro ⟨len, range, distinct⟩
    refine ⟨by lia, fun i h1 h2 => range i ⟨h1, by lia⟩, fun i j h1 h2 h3 h4 e => ?_⟩
    exact (distinct i ⟨h1, by lia⟩ j ⟨h3, by lia⟩).resolve_right (· e)
  · rintro ⟨len, range, distinct⟩
    refine ⟨by lia, fun i h => range i h.1 (by lia), fun i hi j hj => ?_⟩
    exact (Classical.em (i = j)).imp_right fun ne e => ne (distinct i j hi.1 (by lia) hj.1 (by lia) e)

theorem rawP_iff {n : Int} (hn : 0 ≤ n) (t : List Int) : specIspermOf t n ↔ IsP n.toNat t := by
  have h := rawP_nat n.toNat t
  rwa [Int.toNat_of_nonneg hn] at h

theorem dfn_true (c n : Int) : specDecodeDefined c n := by
  intro i hi
  rw [mem_irange] at hi
  exact pow_ne_zero _ (by lia)

theorem isP_idn (m : Nat) : IsP m ((Vjl.irange (1 : Int) (m : Int)).map (fun i => i)) := isP_ident m

theorem perms_toNat (m : Nat) : (specPerms (m : Int)).toNat = m.factorial := by
  rw [perms_nat]
  exact Int.toNat_natCast _

theorem reaches_closure (m : Nat) {G : List (List Int)} (hG : ∀ g ∈ G, IsP m g) {p : List Int}
    (hp : IsP m p) : specInGroupValueDefined G m p ∧ (specInGroupValue G m p = true ↔ InClosure m G p) := by
  have b := reaches_bridge hG (isP_idn m) (t := p) (specPerms (m : Int))
  refine ⟨b.1, ?_⟩
  rw [specInGroupValue, b.2, perms_toNat]
  exact reach_iff hG hp

theorem in_group_iff {n : Int} (hn : 0 ≤ n) {G : List (List Int)} (hG : ∀ g ∈ G, IsP n.toNat g)
    {p : List Int} (hp : IsP n.toNat p) :
    specInGroupValueDefined G n p ∧ (specInGroupValue G n p = true ↔ InClosure n.toNat G p) := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by lia⟩
  rw [Int.toNat_natCast] at hG hp ⊢
  exact reaches_closure m hG hp

theorem ss_math {n : Int} (hn : 0 ≤ n) {G R : List (List Int)} (hG : ∀ g ∈ G, IsP n.toNat g)
    (hR : ∀ r ∈ R, IsP n.toNat r)
    (heq : ∀ p, IsP n.toNat p → (InClosure n.toNat R p ↔ InClosure n.toNat G p)) :
    (∀ k ∈ irange 1 (R.length : Int), specIspermOf R⟦k⟧ n) ∧ (0 ≤ n ∧
      ∀ c ∈ irange 0 (n ^ n.toNat - 1),
        (specDecodeDefined c n ∧ ¬ specIspermOf (specDecode c n) n) ∨
        ((specDecodeDefined c n ∧ specIspermOf (specDecode c n) n) ∧ (specDecodeDefined c n ∧
          specInGroupValueDefined R n (specDecode c n) ∧ specDecodeDefined c n ∧ specInGroupValueDefined G n (specDecode c n) ∧
          specInGroupValue R n (specDecode c n) = specInGroupValue G n (specDecode c n)))) := by
  refine ⟨fun k hk => (rawP_iff hn _).mpr (hR _ (idx_mem (mem_irange.mp hk).1 (mem_irange.mp hk).2)), hn, fun c _ => ?_⟩
  by_cases hp : specIspermOf (specDecode c n) n
  · have hp' := (rawP_iff hn _).mp hp
    have bR := in_group_iff hn hR hp'
    have bG := in_group_iff hn hG hp'
    refine Or.inr ⟨⟨dfn_true _ _, hp⟩, dfn_true _ _, bR.1, dfn_true _ _, bG.1, ?_⟩
    rw [Bool.eq_iff_iff, bR.2, bG.2]
    exact heq _ hp'
  · exact Or.inl ⟨dfn_true _ _, hp⟩

theorem co_math {n : Int} (hn : 0 ≤ n) {G : List (List Int)} (hG : ∀ g ∈ G, IsP n.toNat g) {g : List Int}
    (hg : IsP n.toNat g) (b : Bool) (hb : b = true ↔ InClosure n.toNat G g) :
    specInGroupValueDefined G n g ∧ b = specInGroupValue G n g := by
  have h := in_group_iff hn hG hg
  refine ⟨h.1, ?_⟩
  rw [Bool.eq_iff_iff, hb, h.2]

theorem cond_iff (m : Nat) {G : List (List Int)} (hG : ∀ g ∈ G, IsP m g) (c : Int) :
    ((specDecodeDefined c m ∧ specIspermOf (specDecode c m) m) ∧ (specDecodeDefined c m ∧ specInGroup G m (specDecode c m))) ↔
    IsP m (decode m c) ∧ InClosure m G (decode m c) := by
  constructor
  · rintro ⟨⟨-, hp⟩, -, -, hr⟩
    have hp' := (rawP_nat m _).mp hp
    exact ⟨hp', (reaches_closure m hG hp').2.mp hr⟩
  · rintro ⟨hp', hc⟩
    have h := reaches_closure m hG hp'
    exact ⟨⟨dfn_true _ _, (rawP_nat m _).mpr hp'⟩, dfn_true _ _, h.1, h.2.mpr hc⟩

theorem go_math {n : Int} (hn : 0 ≤ n) {G : List (List Int)} (hG : ∀ g ∈ G, IsP n.toNat g) (r : Int)
    (hr : r = (Nat.card (Subgroup.closure (gensP n.toNat G)) : Int)) :
    specGroupSizeDefined G n ∧ r = specGroupSize G n := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, n = m := ⟨n.toNat, by lia⟩
  rw [Int.toNat_natCast] at hG hr
  refine ⟨⟨hn, fun c _ => ⟨dfn_true _ _, fun ⟨_, perm⟩ =>
    ⟨dfn_true _ _, (reaches_closure m hG ((rawP_nat m _).mp perm)).1⟩⟩⟩, ?_⟩
  rw [hr, specGroupSize, Int.toNat_natCast]
  refine (count_closure m G hG _ ?_).symm
  intro c _ _
  exact cond_iff m hG c

theorem gens_mem {n : Int} {G : List (List Int)} (hGP : ∀ k ∈ irange (1 : Int) (G.length : Int), IsP n.toNat G⟦k⟧) :
    ∀ g ∈ G, IsP n.toNat g := by
  intro g hg
  obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hg
  have := hGP ((k : Int) + 1) (mem_irange.mpr ⟨by lia, by lia⟩)
  simpa [idx, List.getD_eq_getElem?_getD, hk] using this

theorem sift_step {n i : Int} {T : List (List Int)} {h : List Int} (hi : 0 ≤ i) (hin : i < n) :
    siftFrom n.toNat T h i.toNat =
      if i + 1 < h⟦i + 1⟧ then
        if T⟦i * n + h⟦i + 1⟧⟧ = [] then some (i * n + h⟦i + 1⟧, h)
        else siftFrom n.toNat T (comp (inv n.toNat T⟦i * n + h⟦i + 1⟧⟧) h) (i + 1).toNat
      else siftFrom n.toNat T h (i + 1).toNat := by
  rw [siftFrom]
  have e1 : ((i.toNat : Nat) : Int) = i := Int.toNat_of_nonneg hi
  have e2 : ((n.toNat : Nat) : Int) = n := Int.toNat_of_nonneg (by lia)
  have e3 : i.toNat + 1 = (i + 1).toNat := by lia
  simp only [e1, e2, e3, show i.toNat < n.toNat by lia, ite_true]

theorem sift_done {n i : Int} {T : List (List Int)} {h : List Int} (hin : n ≤ i) :
    siftFrom n.toNat T h i.toNat = none := by
  rw [siftFrom, ite_eq_right (Nat.not_lt.mpr (Int.toNat_le_toNat hin))]

theorem idx_comp {a b : List Int} {k : Int} (h1 : 1 ≤ k) (h2 : k ≤ b.length) :
    (comp a b)⟦k⟧ = a⟦b⟦k⟧⟧ := by
  unfold comp idx
  obtain ⟨m, rfl⟩ : ∃ m : Nat, k = (m : Int) + 1 := ⟨(k - 1).toNat, by lia⟩
  have hm : m < b.length := by lia
  simp [List.getD_eq_getElem?_getD, hm]

theorem cov_step {n : Nat} {G T : List (List Int)} {k : Int} (h0 : 0 ≤ k) (h1 : k < G.length)
    (hT : Good n G T) (hc : Cov n (G.take k.toNat) T) (hg : IsP n G⟦k + 1⟧) :
    Cov n (G.take (k + 1).toNat) (insertT n T G⟦k + 1⟧) := by
  rw [take_succ_idx G k h0 h1]
  intro g hg'
  rcases List.mem_append.mp hg' with hg' | hg'
  · exact (insert_covers hT hg).2 (hc g hg')
  · rw [List.mem_singleton.mp hg']; exact (insert_covers hT hg).1

theorem complete_of {n : Int} {T : List (List Int)} (hn : 0 ≤ n)
    (h : ∀ x ∈ irange (1 : Int) (n * n), ∀ y ∈ irange (1 : Int) (n * n), T⟦x⟧ ≠ [] → T⟦y⟧ ≠ [] →
      siftFrom n.toNat T (comp T⟦x⟧ T⟦y⟧) 0 = none) : Complete n.toNat T := by
  intro a b h1 h2 h3 h4 h5 h6
  have e : ((n.toNat : Nat) : Int) * (n.toNat : Nat) = n * n := by rw [Int.toNat_of_nonneg hn]
  rw [e] at h2 h4
  exact h a (mem_irange.mpr ⟨h1, h2⟩) b (mem_irange.mpr ⟨h3, h4⟩) h5 h6

theorem cntI_succ (T : List (List Int)) (off : Int) (k : Nat) :
    cntI T off (k + 1) = cntI T off k + (if T⟦off + k + 1⟧ ≠ [] then 1 else 0) := by
  unfold cntI
  rw [List.range_succ]
  by_cases h : T⟦off + k + 1⟧ = [] <;> simp [h, List.filter_append]

theorem prod_succ (f : Nat → Int) (k : Nat) :
    ((List.range (k + 1)).map f).prod = ((List.range k).map f).prod * f k := by
  rw [List.range_succ, List.map_append, List.prod_append]; simp

theorem entries_append (A : List (List Int)) (x : List Int) :
    entries (A ++ [x]) = entries A ++ (if x = [] then [] else [x]) := by
  unfold entries; rw [List.filter_append]; by_cases h : x = [] <;> simp [h]

theorem entries_len (T : List (List Int)) (k : Nat) : (entries (T.take k)).length ≤ k := by
  unfold entries
  exact (List.length_filter_le _ _).trans (by simp)

theorem row_zero (n : Int) : row 0 n = 0 := Int.zero_mul n
theorem row_succ (i n : Int) : row (i + 1) n = row i n + n := by simp [row, Int.add_mul]
theorem row_pred (i n : Int) : row i n = row (i - 1) n + n := by simp [row, Int.sub_mul]
theorem row_nonneg {i n : Int} (h0 : 0 ≤ i) (h1 : 0 ≤ n) : 0 ≤ row i n := Int.mul_nonneg h0 h1
theorem row_le {i n : Int} (h0 : 0 ≤ i) (h1 : i < n) : row i n + n ≤ n * n := row_end_le h0 h1

theorem isP_rng' {n : Nat} {t : List Int} {k : Int} (h : IsP n t) (h1 : 1 ≤ k) (h2 : k ≤ n) :
    1 ≤ t⟦k⟧ ∧ t⟦k⟧ ≤ n := h.2.1 k h1 h2

theorem isP_len' {n : Nat} {t : List Int} (h : IsP n t) : t.length = n := h.1

theorem perms_at {n a : Int} {T : List (List Int)} (hS : Perms n T) (h1 : 1 ≤ a) (h2 : a ≤ n * n)
    (h3 : 0 < (T⟦a⟧).length) : IsP n.toNat T⟦a⟧ := hS a h1 h2 h3

theorem isP_self {n : Nat} {t : List Int} (h : IsP n t) : IsP t.length t := by rw [h.1]; exact h

theorem isP_inv' {n : Nat} {t : List Int} (h : IsP n t) : IsP n (inv t.length t) := by
  rw [h.1]; exact isP_inv h

theorem slot_bounds {n i : Int} {h : List Int} (hP : IsP n.toNat h) (hi : 0 ≤ i) (hin : i < n) :
    1 ≤ row i n + h⟦i + 1⟧ ∧ row i n + h⟦i + 1⟧ ≤ n * n := by
  have := isP_rng' hP (k := i + 1) (by lia) (by lia)
  have := row_le hi hin
  have := row_nonneg hi (by lia : 0 ≤ n)
  lia

theorem sift_found {n i : Int} {T : List (List Int)} {h : List Int} (hi : 0 ≤ i) (hin : i < n := by assumption)
    (hj : i + 1 < h⟦i + 1⟧ := by assumption) (he : ((T⟦row i n + h⟦i + 1⟧⟧).length : Int) = 0 := by assumption) :
    siftFrom n.toNat T h i.toNat = some (row i n + h⟦i + 1⟧, h) := by
  unfold row at *
  rw [sift_step hi hin, ite_eq_left hj, ite_eq_left (List.eq_nil_of_length_eq_zero (by lia))]

theorem sift_next {n i : Int} {T : List (List Int)} {h : List Int} (hS : Perms n T) (hP : IsP n.toNat h)
    (hi : 0 ≤ i) (hin : i < n := by assumption) (hj : i + 1 < h⟦i + 1⟧ := by assumption)
    (he : ¬((T⟦row i n + h⟦i + 1⟧⟧).length : Int) = 0 := by assumption) :
    siftFrom n.toNat T h i.toNat =
      siftFrom n.toNat T (comp (inv (T⟦row i n + h⟦i + 1⟧⟧).length T⟦row i n + h⟦i + 1⟧⟧) h) (i + 1).toNat := by
  have hb := slot_bounds hP hi hin
  have ht := perms_at hS hb.1 hb.2 (by lia)
  unfold row at *
  rw [sift_step hi hin, ite_eq_left hj, ite_eq_right (fun e => he (by rw [e]; rfl)), ht.1]

theorem sift_skip {n i : Int} {T : List (List Int)} {h : List Int} (hi : 0 ≤ i) (hin : i < n := by assumption)
    (hj : ¬i + 1 < h⟦i + 1⟧ := by assumption) : siftFrom n.toNat T h i.toNat = siftFrom n.toNat T h (i + 1).toNat := by
  rw [sift_step hi hin, ite_eq_right hj]

theorem comp_of {left right result : List Int} {i : Int} (hl : result.length = right.length)
    (h : ∀ k ∈ irange 1 i, result⟦k⟧ = left⟦right⟦k⟧⟧) (hi : right.length ≤ i) : result = comp left right :=
  list_ext_idx (by rw [hl]; simp [comp]) fun k h1 h2 => by
    rw [idx_comp h1 (by lia)]; exact h k (mem_irange.mpr ⟨h1, by lia⟩)

theorem inv_of {t r : List Int} {i : Int} (hP : IsP t.length t) (hl : r.length = t.length)
    (h : ∀ k ∈ irange 1 i, r⟦t⟦k⟧⟧ = k) (hi : t.length ≤ i) : r = inv t.length t :=
  inv_unique hP hl fun k h1 h2 => h k (mem_irange.mpr ⟨h1, by lia⟩)

theorem inv_step {t r : List Int} {i : Int} (hP : IsP t.length t) (hl : r.length = t.length)
    (h : ∀ k ∈ irange 1 i, r⟦t⟦k⟧⟧ = k) (h0 : 0 ≤ i) (hi : i < t.length) :
    ∀ k ∈ irange 1 (i + 1), r⟦t⟦i + 1⟧ ↦ i + 1⟧⟦t⟦k⟧⟧ = k := by
  intro k hk
  rw [mem_irange] at hk
  have hb := hP.2.1 (i + 1) (by lia) (by lia)
  rw [idx_set]
  by_cases e : k = i + 1
  · rw [e, ite_eq_left rfl, ite_eq_left (by lia)]
  · have hk2 := hP.2.1 k hk.1 (by lia)
    have hne : t⟦k⟧ ≠ t⟦i + 1⟧ := fun q => e (hP.2.2 k (i + 1) hk.1 (by lia) (by lia) (by lia) q)
    rw [ite_eq_right (by lia)]
    exact h k (mem_irange.mpr ⟨hk.1, by lia⟩)

theorem row_full {i n : Int} (h : i = n) : row i n = n * n := by rw [h]; rfl
theorem row_le' {i n : Int} (h0 : 0 ≤ i) (h1 : i ≤ n) : row i n ≤ n * n :=
  Int.mul_le_mul_of_nonneg_right h1 (by lia)

theorem replicate_snoc' {α : Type} (k : Int) (a : α) (hk : 0 ≤ k) :
    List.replicate k.toNat a ++ [a] = List.replicate (k + 1).toNat a := (replicate_snoc k a hk).symm

theorem nat_mul_eq {n : Int} (h : 0 ≤ n) : ((n.toNat * n.toNat : Nat) : Int) = n * n := by
  rw [Int.natCast_mul, Int.toNat_of_nonneg h]

theorem good_len' {n : Int} {G T : List (List Int)} (hT : Good n.toNat G T) (hn : 0 ≤ n) :
    (T.length : Int) = n * n := by rw [hT.1, nat_mul_eq hn]

theorem good_at {n a : Int} {G T : List (List Int)} (hT : Good n.toNat G T) (hn : 0 ≤ n) (h1 : 1 ≤ a)
    (h2 : a ≤ n * n) (h3 : 0 < ((T⟦a⟧).length : Int)) : IsP n.toNat T⟦a⟧ :=
  (good_entry hT h1 (by rw [Int.toNat_of_nonneg hn]; exact h2) (List.ne_nil_of_length_pos (by lia))).1

theorem good_perms {n : Int} {G T : List (List Int)} (hT : Good n.toNat G T) (hn : 0 ≤ n) : Perms n T :=
  fun _ h1 h2 h3 => good_at hT hn h1 h2 (by lia)

theorem isP_of_raw {n : Int} {t : List Int} (h : specIspermOf t n) (hn : 0 ≤ n) : IsP n.toNat t :=
  (rawP_iff hn t).mp h

theorem good_init' {n s : Int} (G : List (List Int)) (h : s = n * n) (hn : 0 ≤ n) :
    Good n.toNat G (List.replicate s.toNat []) := by
  rw [h, toNat_mul_self hn]; exact good_init _ _

theorem cov_nil {n : Nat} (G T : List (List Int)) : Cov n (G.take 0) T := by
  intro g hg; simp at hg

theorem cov_full {n : Nat} {G T : List (List Int)} {k : Int} (h : Cov n (G.take k.toNat) T)
    (hk : k = G.length) : Cov n G T := by
  rwa [show k.toNat = G.length by lia, List.take_length] at h

theorem good_gen {n k : Int} {G T : List (List Int)} (hT : Good n.toNat G T) (hn : 0 ≤ n)
    (hg : specIspermOf G⟦k⟧ n) (h1 : 1 ≤ k) (h2 : k ≤ G.length) :
    Good n.toNat G (insertT n.toNat T G⟦k⟧) :=
  good_insert hT (isP_of_raw hg hn) (closure_gen (Vjl.idx_mem h1 h2))

theorem cov_gen {n k : Int} {G T : List (List Int)} (hc : Cov n.toNat (G.take k.toNat) T)
    (hT : Good n.toNat G T) (hn : 0 ≤ n) (hg : specIspermOf G⟦k + 1⟧ n) (h0 : 0 ≤ k) (h1 : k < G.length) :
    Cov n.toNat (G.take (k + 1).toNat) (insertT n.toNat T G⟦k + 1⟧) :=
  cov_step h0 h1 hT hc (isP_of_raw hg hn)

theorem closed_zero {n a : Int} (T : List (List Int)) (h : a = 0) : ClosedUpTo n T a := by
  intro x hx; simp [mem_irange] at hx; lia

theorem closed_skip {n a : Int} {T : List (List Int)} (h : ClosedUpTo n T a)
    (he : ((T⟦a + 1⟧).length : Int) ≤ 0) : ClosedUpTo n T (a + 1) := by
  intro x hx y hy h1 h2
  rw [mem_irange] at hx
  by_cases e : x = a + 1
  · subst e; lia
  · exact h x (mem_irange.mpr ⟨hx.1, by lia⟩) y hy h1 h2

theorem closed_row {n a b : Int} {T : List (List Int)} (h : ClosedUpTo n T (a - 1)) (hr : RowDone n T T⟦a⟧ b)
    (hb : b = n * n) : ClosedUpTo n T a := by
  intro x hx y hy h1 h2
  rw [mem_irange] at hx
  by_cases e : x = a
  · subst e hb; exact hr y hy h2
  · exact h x (mem_irange.mpr ⟨hx.1, by lia⟩) y hy h1 h2

theorem complete_of' {n a : Int} {T : List (List Int)} (h : ClosedUpTo n T a) (ha : a = n * n) (hn : 0 ≤ n) :
    Complete n.toNat T := by
  subst ha
  refine complete_of hn fun x hx y hy hx0 hy0 => ?_
  have := h x hx y hy (List.length_pos_of_ne_nil hx0) (List.length_pos_of_ne_nil hy0)
  exact Option.isNone_iff_eq_none.mp (by simpa using this)

theorem row_zero' {n b : Int} (T : List (List Int)) (l : List Int) (h : b = 0) : RowDone n T l b := by
  intro y hy; simp [mem_irange] at hy; lia

theorem row_skip {n b : Int} {T : List (List Int)} {l : List Int} (h : RowDone n T l b)
    (he : ((T⟦b + 1⟧).length : Int) ≤ 0) : RowDone n T l (b + 1) := by
  intro y hy h2
  rw [mem_irange] at hy
  by_cases e : y = b + 1
  · subst e; lia
  · exact h y (mem_irange.mpr ⟨hy.1, by lia⟩) h2

theorem row_step {n b : Int} {T : List (List Int)} {l : List Int} {r : Bool} (h : RowDone n T l b)
    (hs : (siftFrom n.toNat T (comp l T⟦b + 1⟧) 0).isSome = r) (hr : ¬r = true) : RowDone n T l (b + 1) := by
  replace hs : (siftFrom n.toNat T (comp l T⟦b + 1⟧) 0).isSome = false := by cases r with
    | false => exact hs
    | true => exact absurd rfl hr
  intro y hy h2
  rw [mem_irange] at hy
  by_cases e : y = b + 1
  · subst e; exact hs
  · exact h y (mem_irange.mpr ⟨hy.1, by lia⟩) h2

theorem good_pair {n a b : Int} {G T : List (List Int)} (hT : Good n.toNat G T) (hn : 0 ≤ n)
    (ha1 : 1 ≤ a) (ha2 : a ≤ n * n) (ha : 0 < ((T⟦a⟧).length : Int))
    (hb1 : 1 ≤ b) (hb2 : b ≤ n * n) (hb : 0 < ((T⟦b⟧).length : Int)) :
    Good n.toNat G (insertT n.toNat T (comp T⟦a⟧ T⟦b⟧)) := by
  have ea := good_entry hT ha1 (by rw [Int.toNat_of_nonneg hn]; exact ha2) (List.ne_nil_of_length_pos (by lia))
  have eb := good_entry hT hb1 (by rw [Int.toNat_of_nonneg hn]; exact hb2) (List.ne_nil_of_length_pos (by lia))
  exact good_insert hT (isP_comp ea.1 eb.1) (closure_comp ea.1 eb.1 ea.2 eb.2)

theorem cov_ins {n : Nat} {G T : List (List Int)} {g : List Int} (hc : Cov n G T) (hT : Good n G T)
    (hg : IsP n g) : Cov n G (insertT n T g) := fun x hx => (insert_covers hT hg).2 (hc x hx)

theorem keeps {n a : Int} {G T : List (List Int)} {g : List Int} (hT : Good n.toNat G T) (hg : IsP n.toNat g)
    (ha : 0 < ((T⟦a⟧).length : Int)) : T⟦a⟧ = (insertT n.toNat T g)⟦a⟧ :=
  (insert_keeps hT hg (List.ne_nil_of_length_pos (by lia))).symm

theorem empties_lt {n : Nat} {G T : List (List Int)} {g : List Int} {r : Bool} (hT : Good n G T) (hg : IsP n g)
    (hs : (siftFrom n T g 0).isSome = r) (hr : r = true) : empties (insertT n T g) < empties T :=
  insert_empties hT hg (hs.trans hr)

theorem entries_snoc {c : Int} {T : List (List Int)} (h0 : 0 ≤ c) (h1 : c < T.length)
    (h : 0 < ((T⟦c + 1⟧).length : Int)) : entries (T.take c.toNat) ++ [T⟦c + 1⟧] = entries (T.take (c + 1).toNat) := by
  rw [take_succ_idx T c h0 h1, entries_append, ite_eq_right (List.ne_nil_of_length_pos (by lia))]

theorem entries_skip {c : Int} {T : List (List Int)} (h0 : 0 ≤ c) (h1 : c < T.length)
    (h : ((T⟦c + 1⟧).length : Int) ≤ 0) : entries (T.take c.toNat) = entries (T.take (c + 1).toNat) := by
  rw [take_succ_idx T c h0 h1, entries_append, ite_eq_left (List.eq_nil_of_length_eq_zero (by lia)), List.append_nil]

theorem entries_nil (T : List (List Int)) : [] = entries (T.take 0) := rfl

theorem entries_len' {k : Int} (T : List (List Int)) (h : 0 ≤ k) : ((entries (T.take k.toNat)).length : Int) ≤ k := by
  have := entries_len T k.toNat; lia

theorem gens_raw {n : Int} {G : List (List Int)} (h : ∀ k ∈ irange 1 G.length, specIspermOf G⟦k⟧ n) (hn : 0 ≤ n) :
    ∀ g ∈ G, IsP n.toNat g := gens_mem fun k hk => isP_of_raw (h k hk) hn

theorem ss_post {n : Int} {G T : List (List Int)} (hn : 0 ≤ n) (h : ∀ k ∈ irange 1 G.length, specIspermOf G⟦k⟧ n)
    (hT : Good n.toNat G T) (hc : Cov n.toNat G T) : schreier_sims.ensures G n (entries T) :=
  ss_math hn (gens_raw h hn) (fun _ hr => (good_entries hT hr).1)
    (fun _ _ => by unfold InClosure; rw [final_closure hT hc])

theorem co_post {n : Int} {G T : List (List Int)} {g : List Int} (hn : 0 ≤ n)
    (h : ∀ k ∈ irange 1 G.length, specIspermOf G⟦k⟧ n) (hg : specIspermOf g n) (hT : Good n.toNat G T)
    (hc : Cov n.toNat G T) (hC : Complete n.toNat T) (b : Bool) (hb : b = true ↔ siftFrom n.toNat T g 0 = none) :
    contains.ensures G n g b :=
  co_math hn (gens_raw h hn) (isP_of_raw hg hn) b (hb.trans (final_mem hT hc hC (isP_of_raw hg hn)))

theorem cnt_zero (T : List (List Int)) (off : Int) : cntI T off 0 = 0 := rfl

theorem cnt_yes {T : List (List Int)} {off j : Int} (h0 : 0 ≤ j) (h : 0 < ((T⟦off + (j + 1)⟧).length : Int)) :
    (cntI T off (j + 1).toNat : Int) = cntI T off j.toNat + 1 := by
  have e : off + (j.toNat : Int) + 1 = off + (j + 1) := by lia
  rw [show (j + 1).toNat = j.toNat + 1 by lia, cntI_succ,
    ite_eq_left (by rw [e]; exact List.ne_nil_of_length_pos (by lia))]
  push_cast; rfl

theorem cnt_no {T : List (List Int)} {off j : Int} (h0 : 0 ≤ j) (h : ((T⟦off + (j + 1)⟧).length : Int) ≤ 0) :
    (cntI T off (j + 1).toNat : Int) = cntI T off j.toNat := by
  have e : off + (j.toNat : Int) + 1 = off + (j + 1) := by lia
  rw [show (j + 1).toNat = j.toNat + 1 by lia, cntI_succ,
    ite_eq_right (by rw [e, not_not]; exact List.eq_nil_of_length_eq_zero (by lia))]
  rfl

theorem order_zero (n : Int) (T : List (List Int)) : orderUpTo n T 0 = 1 := rfl

theorem order_step {n i off : Int} {T : List (List Int)} (hi : 1 ≤ i) (hoff : off + n = row i n) (hn : 0 ≤ n) :
    orderUpTo n T (i - 1).toNat * (1 + (cntI T off n.toNat : Int)) = orderUpTo n T i.toNat := by
  have e : off = (((i - 1).toNat : Nat) : Int) * ((n.toNat : Nat) : Int) := by
    rw [Int.toNat_of_nonneg (by lia), Int.toNat_of_nonneg hn]; unfold row at hoff; rw [Int.sub_mul]; lia
  have hl : levelCount n.toNat T (i - 1).toNat = cntI T off n.toNat := by unfold levelCount cntI; rw [e]
  rw [show i.toNat = (i - 1).toNat + 1 by lia]
  unfold orderUpTo
  rw [prod_succ, hl, Int.add_comm 1]

theorem cnt_le {T : List (List Int)} {off j : Int} (h : 0 ≤ j) : (cntI T off j.toNat : Int) ≤ j := by
  have : cntI T off j.toNat ≤ j.toNat := (List.length_filter_le _ _).trans (by simp)
  lia

end SchreierSims
