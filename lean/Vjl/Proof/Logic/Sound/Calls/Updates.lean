/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Calls.Frame

namespace Vjl.Logic

theorem reStamp_idem (s : Stamp) : reStamp (reStamp s) = reStamp s := by
  cases s <;> rfl

theorem reStamp_isNew {a b : Stamp} (h : reStamp a = reStamp b) : a.isNew = b.isNew := by
  cases a <;> cases b <;> first | rfl | cases h

def VecUpd (o o' : SObj) : Prop :=
  ∃ (e e' : Ty) (r : Nat) (xs : List e.M) (xs' : List e'.M) (s : Stamp) (n : Nat),
    o = .vec e r xs s n ∧ o' = .vec e' r xs' s n

def VVUpd (t₀ : Nat) (o o' : SObj) : Prop :=
  ∃ (e e' : Ty) (r : Nat) (rs rs' : List Nat) (xss : List (List e.M)) (xss' : List (List e'.M))
    (s : Stamp) (n : Nat), o = .vecvec e r rs xss s n ∧ o' = .vecvec e' r rs' xss' (reStamp s) t₀

def CellUpd (o o' : SObj) : Prop :=
  ∃ (g g' r : Nat) (vs vs' : List SVal) (s : Stamp) (n : Nat), o = .cell g r vs s n ∧ o' = .cell g' r vs' s n

def Upd (ks : List Nat) (h' : Heap) (t₀ : Nat) (W : List Nat) (k : Nat) (o o' : SObj) : Prop :=
  k ∈ ks ∧ o'.Holds h' ∧ (k ∈ W ∨ o.stamp.isNew = true) ∧ (VecUpd o o' ∨ VVUpd t₀ o o' ∨ CellUpd o o')

structure UInv (st : St) (ks : List Nat) (h' : Heap) (t₀ : Nat) (cur : St) : Prop where
  regs : cur.regs = st.regs
  time : cur.time = st.time
  len : cur.objs.length = st.objs.length
  wrote : ∀ k ∈ st.wrote, k ∈ cur.wrote
  live : ∀ k ∈ cur.wrote, ∃ o', cur.objs[k]? = some o' ∧ o' ≠ .none
  objs : ∀ k o, st.objs[k]? = some o →
    ∃ o', cur.objs[k]? = some o' ∧ (o' = o ∨ Upd ks h' t₀ cur.wrote k o o')

def Updated (st : St) (ks : List Nat) (h' : Heap) (t₀ : Nat) (cur : St) (k : Nat) : Prop :=
  ∃ o o', st.objs[k]? = some o ∧ cur.objs[k]? = some o' ∧ Upd ks h' t₀ cur.wrote k o o'

theorem Upd.mono {ks : List Nat} {h' : Heap} {t₀ : Nat} {W W' : List Nat} {k : Nat} {o o' : SObj}
    (H : Upd ks h' t₀ W k o o') (hW : ∀ j ∈ W, j ∈ W') : Upd ks h' t₀ W' k o o' :=
  ⟨H.1, H.2.1, H.2.2.1.imp (hW k) id, H.2.2.2⟩

theorem Upd.ne_none {ks : List Nat} {h' : Heap} {t₀ : Nat} {W : List Nat} {k : Nat} {o o' : SObj}
    (H : Upd ks h' t₀ W k o o') : o' ≠ .none := by
  rcases H.2.2.2 with ⟨_, _, _, _, _, _, _, _, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, _, rfl⟩ |
    ⟨_, _, _, _, _, _, _, _, rfl⟩ <;> intro h <;> cases h

theorem Upd.ref {ks : List Nat} {h' : Heap} {t₀ : Nat} {W : List Nat} {k : Nat} {o o' : SObj}
    (H : Upd ks h' t₀ W k o o') : o'.ref = o.ref := by
  rcases H.2.2.2 with ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩ <;> rfl

theorem St.write_objs (cur : St) (k : Nat) (o : SObj) : (cur.write k o).objs = cur.objs.set k o :=
  rfl

theorem St.write_wrote (cur : St) (k : Nat) (o : SObj) :
    (∀ j ∈ cur.wrote, j ∈ (cur.write k o).wrote) ∧
    (k ∈ (cur.write k o).wrote ∨ (cur.obj k).stamp.isNew = true) ∧
    (∀ j ∈ (cur.write k o).wrote, j = k ∨ j ∈ cur.wrote) := by
  have ew : (cur.write k o).wrote = (match (cur.obj k).stamp.isNew with
      | true => cur.wrote
      | false => k :: cur.wrote) := rfl
  rw [ew]
  cases hn : (cur.obj k).stamp.isNew <;> dsimp only
  · exact ⟨fun j hj => List.mem_cons_of_mem _ hj, Or.inl (List.mem_cons_self ..),
      fun j hj => List.mem_cons.mp hj⟩
  · exact ⟨fun j hj => hj, Or.inr rfl, fun j hj => Or.inr hj⟩

theorem UInv.write {st cur : St} {ks : List Nat} {h' : Heap} {t₀ : Nat} (I : UInv st ks h' t₀ cur)
    {k : Nat} {o on : SObj} (hk : st.objs[k]? = some o) (hks : k ∈ ks) (hH : on.Holds h')
    (hU : VecUpd o on ∨ VVUpd t₀ o on ∨ CellUpd o on)
    (hstamp : (cur.obj k).stamp.isNew = o.stamp.isNew) :
    UInv st ks h' t₀ (cur.write k on) ∧ Updated st ks h' t₀ (cur.write k on) k ∧
      (∀ j, Updated st ks h' t₀ cur j → Updated st ks h' t₀ (cur.write k on) j) := by
  obtain ⟨w1, w2, w3⟩ := St.write_wrote cur k on
  have hkl : k < cur.objs.length := by rw [I.len]; exact lt_of_get hk
  have hget : (cur.write k on).objs[k]? = some on := by
    rw [St.write_objs, List.getElem?_set_self hkl]
  have hne : ∀ j, j ≠ k → (cur.write k on).objs[j]? = cur.objs[j]? := fun j hj => by
    rw [St.write_objs, List.getElem?_set_ne (Ne.symm hj)]
  have hw : k ∈ (cur.write k on).wrote ∨ o.stamp.isNew = true := by
    rcases w2 with h | h
    · exact Or.inl h
    · exact Or.inr (hstamp ▸ h)
  have hupd : Upd ks h' t₀ (cur.write k on).wrote k o on := ⟨hks, hH, hw, hU⟩
  have honn : on ≠ .none := hupd.ne_none
  refine ⟨⟨I.regs, I.time, ?_, fun j hj => w1 j (I.wrote j hj), ?_, ?_⟩, ⟨o, on, hk, hget, hupd⟩, ?_⟩
  · rw [St.write_objs, List.length_set]; exact I.len
  · intro j hj
    by_cases hjk : j = k
    · subst hjk; exact ⟨on, hget, honn⟩
    · rcases w3 j hj with rfl | hj'
      · exact absurd rfl hjk
      · obtain ⟨o', h1, h2⟩ := I.live j hj'
        exact ⟨o', by rw [hne j hjk]; exact h1, h2⟩
  · intro j oj hj
    by_cases hjk : j = k
    · subst hjk; rw [hk] at hj; cases hj; exact ⟨on, hget, Or.inr hupd⟩
    · obtain ⟨o', h1, h2⟩ := I.objs j oj hj
      refine ⟨o', by rw [hne j hjk]; exact h1, h2.imp id fun u => u.mono w1⟩
  · intro j ⟨oj, oj', h1, h2, h3⟩
    by_cases hjk : j = k
    · subst hjk; rw [hk] at h1; cases h1; exact ⟨o, on, hk, hget, hupd⟩
    · exact ⟨oj, oj', h1, by rw [hne j hjk]; exact h2, h3.mono w1⟩

theorem UInv.cur_shape {st cur : St} {ks : List Nat} {h' : Heap} {t₀ : Nat} (I : UInv st ks h' t₀ cur)
    {k : Nat} {o : SObj} (hk : st.objs[k]? = some o) :
    ∃ o', cur.obj k = o' ∧ (o' = o ∨ VecUpd o o' ∨ VVUpd t₀ o o' ∨ CellUpd o o') := by
  obtain ⟨o', h1, h2⟩ := I.objs k o hk
  exact ⟨o', getD_of_get h1, h2.imp id fun u => u.2.2.2⟩

theorem Ty.ofSValP_obj (t : Ty) (k : Nat) : Ty.ofSValP t (.obj k) = none := by
  induction t using Ty.rec (motive_2 := fun _ => True) with
  | tagged _ _ _ ih => exact ih
  | _ => first | rfl | trivial

theorem updMods_inv (st : St) (h' : Heap) (ks mods : List Nat) (t₀ : Nat) :
    ∀ (ts : List Ty) (i : Nat) (vs : List SVal) (ws : List Value) (xs ys : Ty.Ms ts)
      (rss : List (List Nat)) (cur : St) (ks' : List Nat),
    UInv st ks h' t₀ cur → Ty.ofSVals st.objs ts vs = some xs → SVal.Encs st.objs vs ws →
    Ty.HoldsAll h' ts ws ys → HRel mods h' ts i ws xs ys rss → modObjs mods i vs = some ks' →
    (∀ k ∈ ks', k ∈ ks) →
    UInv st ks h' t₀ (updMods mods t₀ ts i vs ys rss cur) ∧
      (∀ j, Updated st ks h' t₀ cur j → Updated st ks h' t₀ (updMods mods t₀ ts i vs ys rss cur) j) ∧
      (∀ k ∈ ks', Updated st ks h' t₀ (updMods mods t₀ ts i vs ys rss cur) k)
  | [], i, vs, ws, xs, ys, rss, cur, ks', I, H, He, Hh, Hr, Hm, Hk => by
    cases vs with
    | nil =>
      simp only [modObjs, Option.some.injEq] at Hm; subst Hm
      exact ⟨I, fun _ h => h, fun _ hk => absurd hk List.not_mem_nil⟩
    | cons => simp only [Ty.ofSVals] at H; cases H
  | t :: ts, i, vs, ws, (x, xs), (y, ys), rss, cur, ks', I, H, He, Hh, Hr, Hm, Hk => by
    cases vs with
    | nil => simp only [Ty.ofSVals] at H; cases H
    | cons v vs =>
      cases He with
      | cons hv hvs =>
        rename_i w ws
        simp only [Ty.ofSVals] at H
        split at H
        · rename_i x' xs' e1 e2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj H)
          obtain ⟨w', ws', ew, hy, hys⟩ := Hh
          injection ew with ew1 ew2
          subst ew1 ew2
          obtain ⟨ks'', Hm', hc⟩ := modObjs_cons Hm
          have Hk' : ∀ k ∈ ks'', k ∈ ks := by
            rcases hc with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
            · exact Hk
            · exact fun k hk => Hk k (List.mem_cons_of_mem _ hk)
          cases hm : memN i mods
          · rcases hc with ⟨_, rfl⟩ | ⟨_, hm', _⟩
            · simp only [HRel, hm] at Hr
              have eu : updMods mods t₀ (t :: ts) i (v :: vs) (y, ys) rss cur =
                  updMods mods t₀ ts (i + 1) vs ys rss cur := by
                simp only [updMods, hm]
              rw [eu]
              exact updMods_inv st h' ks mods t₀ ts (i + 1) vs _ xs' ys rss cur ks' I e2 hvs hys Hr.2 Hm' Hk
            · rw [hm] at hm'; cases hm'
          · rcases hc with ⟨hm', _⟩ | ⟨k, _, rfl, rfl⟩
            · rw [hm] at hm'; cases hm'
            · have hkk : k ∈ ks := Hk k (List.mem_cons_self ..)
              obtain ⟨o, hko, _, rfl⟩ := SObj.enc_live hv
              obtain ⟨o', hcur, hsh⟩ := I.cur_shape hko
              have finish : ∀ (cur₁ : St) (rss₁ : List (List Nat)),
                  updMods mods t₀ (t :: ts) i (.obj k :: vs) (y, ys) rss cur =
                    updMods mods t₀ ts (i + 1) vs ys rss₁ cur₁ →
                  UInv st ks h' t₀ cur₁ → Updated st ks h' t₀ cur₁ k →
                  (∀ j, Updated st ks h' t₀ cur j → Updated st ks h' t₀ cur₁ j) →
                  HRel mods h' ts (i + 1) ws xs' ys rss₁ →
                  UInv st ks h' t₀ (updMods mods t₀ (t :: ts) i (.obj k :: vs) (y, ys) rss cur) ∧
                    (∀ j, Updated st ks h' t₀ cur j →
                      Updated st ks h' t₀ (updMods mods t₀ (t :: ts) i (.obj k :: vs) (y, ys) rss cur) j) ∧
                    (∀ k' ∈ k :: ks'',
                      Updated st ks h' t₀ (updMods mods t₀ (t :: ts) i (.obj k :: vs) (y, ys) rss cur) k') := by
                intro cur₁ rss₁ eu I1 U1 P1 Hr1
                rw [eu]
                obtain ⟨I2, P2, U2⟩ := updMods_inv st h' ks mods t₀ ts (i + 1) vs _ xs' ys rss₁ cur₁ ks''
                  I1 e2 hvs hys Hr1 Hm' Hk'
                refine ⟨I2, fun j hj => P2 j (P1 j hj), fun k' hk' => ?_⟩
                rcases List.mem_cons.mp hk' with rfl | hk'
                · exact P2 _ U1
                · exact U2 k' hk'
              cases t with
              | vec e =>
                simp only [Ty.ofSVal] at e1
                rw [getD_of_get hko] at e1
                obtain ⟨r, s, n, rfl⟩ := SObj.vecAs_eq e1
                simp only [HRel, hm, VVHead] at Hr
                obtain ⟨ρ, eρ, hiv⟩ := hy
                injection eρ with eρ
                subst eρ
                have hcur' : ∃ (e' : Ty) (xs' : List e'.M), cur.obj k = .vec e' r xs' s n := by
                  rcases hsh with rfl | ⟨_, e', _, _, xs', _, _, h1, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ |
                    ⟨_, _, _, _, _, _, _, h1, _⟩
                  · exact ⟨e, x', hcur⟩
                  · injection h1 with _ h2 _ h3 h4; subst h2 h3 h4; exact ⟨e', xs', hcur⟩
                  · cases h1
                  · cases h1
                obtain ⟨e', xs'', hc'⟩ := hcur'
                obtain ⟨I1, U1, P1⟩ := I.write (on := .vec e r y s n) hko hkk hiv
                  (Or.inl ⟨e, e, r, x', y, s, n, rfl, rfl⟩) (by rw [hc']; rfl)
                exact finish _ rss (by simp only [updMods, hm, updObj, hc']) I1 U1 P1 Hr
              | vecvec e =>
                simp only [Ty.ofSVal] at e1
                rw [getD_of_get hko] at e1
                obtain ⟨r, refs, s, n, rfl⟩ := SObj.vecvecAs_eq e1
                simp only [HRel, hm, VVHead] at Hr
                obtain ⟨rs, rss', rfl, ⟨ρ, eρ, hiv⟩, Hr⟩ := Hr
                injection eρ with eρ
                subst eρ
                have hcur' : ∃ (e' : Ty) (rs' : List Nat) (xss' : List (List e'.M)) (s' : Stamp) (n' : Nat),
                    cur.obj k = .vecvec e' r rs' xss' s' n' ∧ reStamp s' = reStamp s := by
                  rcases hsh with rfl | ⟨_, _, _, _, _, _, _, h1, _⟩ | ⟨_, e', _, _, rs', _, xss', _, _, h1, rfl⟩ |
                    ⟨_, _, _, _, _, _, _, h1, _⟩
                  · exact ⟨e, refs, x', s, n, hcur, rfl⟩
                  · cases h1
                  · cases h1; exact ⟨_, _, _, _, _, hcur, reStamp_idem _⟩
                  · cases h1
                obtain ⟨e', rs'', xss'', s', n', hc', hs'⟩ := hcur'
                obtain ⟨I1, U1, P1⟩ := I.write (on := .vecvec e r rs y (reStamp s) t₀) hko hkk hiv
                  (Or.inr (Or.inl ⟨e, e, r, refs, rs, x', y, s, n, rfl, rfl⟩))
                  (by rw [hc']; exact reStamp_isNew hs')
                exact finish _ rss' (by simp only [updMods, hm, updObj, hc', hs']) I1 U1 P1 Hr
              | mstruct g fs =>
                simp only [Ty.ofSVal] at e1
                rw [getD_of_get hko] at e1
                obtain ⟨r, cvs, s, n, rfl, -⟩ := SObj.cellAs_eq e1
                simp only [HRel, hm, VVHead] at Hr
                obtain ⟨ρ, eρ, hw, hok⟩ := hy
                injection eρ with eρ
                subst eρ
                have hcur' : ∃ (g' : Nat) (vs' : List SVal), cur.obj k = .cell g' r vs' s n := by
                  rcases hsh with rfl | ⟨_, _, _, _, _, _, _, h1, _⟩ | ⟨_, _, _, _, _, _, _, _, _, h1, _⟩ |
                    ⟨_, g', _, _, vs', _, _, h1, rfl⟩
                  · exact ⟨g, cvs, hcur⟩
                  · cases h1
                  · cases h1
                  · cases h1; exact ⟨g', vs', hcur⟩
                obtain ⟨g', vs', hc'⟩ := hcur'
                obtain ⟨I1, U1, P1⟩ := I.write (on := .cell g r (Ty.svals fs y) s n) hko hkk
                  ⟨Ty.encs fs y, hw, Ty.svals_encs [] fs y hok⟩
                  (Or.inr (Or.inr ⟨g, g, r, cvs, Ty.svals fs y, s, n, rfl, rfl⟩)) (by rw [hc']; rfl)
                exact finish _ rss (by simp only [updMods, hm, updObj, hc']) I1 U1 P1 Hr
              | _ =>
                rw [Ty.ofSVal_eq_pure _ rfl _ (fun _ _ h => by cases h), Ty.ofSValP_obj] at e1
                cases e1
        · cases H

end Vjl.Logic
