/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Calls.Updates

namespace Vjl.Logic

theorem cls_alloc {ks : List Nat} {h' : Heap} {t₀ : Nat} {W : List Nat} {k b : Nat} {o o' : SObj}
    (H : (k ∉ ks ∧ o' = o) ∨ Upd ks h' t₀ W k o o') (hb : o'.stamp = .alloc b) :
    o'.ref = o.ref ∧ o.stamp = .alloc b := by
  rcases H with ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩⟩
  · exact ⟨rfl, hb⟩
  · exact ⟨rfl, hb⟩
  · exact absurd hb (reStamp_ne_alloc _ _)
  · exact ⟨rfl, hb⟩

theorem cls_shape {ks : List Nat} {h' : Heap} {t₀ : Nat} {W : List Nat} {k : Nat} {o o' : SObj}
    (H : (k ∉ ks ∧ o' = o) ∨ Upd ks h' t₀ W k o o') :
    (o'.reach = o.reach ∧ o'.epoch = o.epoch) ∨ o'.epoch = t₀ := by
  rcases H with ⟨_, rfl⟩ | ⟨_, _, _, ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
    ⟨_, _, _, _, _, _, _, rfl, rfl⟩⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inl ⟨rfl, rfl⟩
  · exact Or.inr rfl
  · exact Or.inl ⟨rfl, rfl⟩

theorem rep_of_uinv {c : RCtx} {st fin : St} {env : Env} {h h' : Heap} {ks M : List Nat}
    (hc : c.Ok) (hR : St.Rep c st env h) (F : Frame h h' M)
    (hM : ∀ ρ ∈ M, ∃ k ∈ ks, ρ = (st.obj k).ref)
    (halias : ∀ j oj, st.objs[j]? = some oj → j ∉ ks → ∀ k ∈ ks, (st.obj k).ref ∉ oj.reach)
    (I : UInv st ks h' st.time fin) (hall : ∀ k ∈ ks, Updated st ks h' st.time fin k) :
    St.Rep c (bump fin) env h' ∧ ObjsSub st.objs fin.objs ∧
      (∀ oj ∈ fin.objs, oj.epoch < st.time → ∀ ρ ∈ oj.reach, ρ < h.length) := by
  obtain ⟨registerCount, regs, heap⟩ := hR
  have cls : ∀ k o', fin.objs[k]? = some o' → ∃ o, st.objs[k]? = some o ∧
      ((k ∉ ks ∧ o' = o) ∨ Upd ks h' st.time fin.wrote k o o') := by
    intro k o' hk
    have hkl : k < st.objs.length := by rw [← I.len]; exact lt_of_get hk
    obtain ⟨o, ho⟩ : ∃ o, st.objs[k]? = some o := ⟨_, List.getElem?_eq_getElem hkl⟩
    obtain ⟨o'', h1, h2⟩ := I.objs k o ho
    rw [hk] at h1; cases h1
    refine ⟨o, ho, ?_⟩
    by_cases hks : k ∈ ks
    · obtain ⟨a, b, ha, hb, hu⟩ := hall k hks
      rw [ho] at ha; cases ha; rw [hk] at hb; cases hb
      exact Or.inr hu
    · rcases h2 with rfl | hu
      · exact Or.inl ⟨hks, rfl⟩
      · exact absurd hu.1 hks
  have hsub : ObjsSub st.objs fin.objs := by
    intro k o hk hne
    obtain ⟨o', h1, h2⟩ := I.objs k o hk
    rcases h2 with rfl | hu
    · exact ⟨o', h1, hne, rfl⟩
    · exact ⟨o', h1, hu.ne_none, hu.ref⟩
  have hrefs : ∀ k, (fin.obj k).ref = (st.obj k).ref := by
    intro k
    show (getD fin.objs k .none).ref = (getD st.objs k .none).ref
    rw [getD_eq, getD_eq]
    cases hk : st.objs[k]? with
    | none =>
      have : fin.objs[k]? = none := by
        rw [List.getElem?_eq_none_iff, I.len]; exact List.getElem?_eq_none_iff.mp hk
      rw [this]
    | some o =>
      obtain ⟨o', h1, h2⟩ := I.objs k o hk
      rw [h1]
      rcases h2 with rfl | hu
      · rfl
      · exact hu.ref
  have hold : ∀ k o, st.objs[k]? = some o → k ∉ ks → o.Holds h' := by
    intro k o hk hks
    refine (heap.objects o (List.mem_of_getElem? hk)).1.frame F fun ρ hρ hm => ?_
    obtain ⟨k', hk', rfl⟩ := hM ρ hρ
    exact halias k o hk hks k' hk' hm
  have ht : (bump fin).time = st.time + 1 := by show fin.time + 1 = _; rw [I.time]
  refine ⟨⟨registerCount, fun i v hv => ?_, fun o' ho' => ?_, ?_, Nat.le_trans heap.heapSize F.1, ?_, I.live, ?_, ?_, ?_⟩,
    hsub, ?_⟩
  · obtain ⟨w, hw, he⟩ := regs i v (I.regs ▸ hv)
    exact ⟨w, hw, he.mono hsub⟩
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp ho'
    obtain ⟨o, ho, hcl⟩ := cls k o' hk
    obtain ⟨a, b, d, e⟩ := heap.objects o (List.mem_of_getElem? ho)
    rw [ht]
    rcases hcl with ⟨hks, rfl⟩ | ⟨_, hH, _, ⟨_, _, _, _, _, _, _, rfl, rfl⟩ | ⟨_, _, _, _, _, _, _, _, _, rfl, rfl⟩ |
      ⟨_, _, _, _, _, _, _, rfl, rfl⟩⟩
    · exact ⟨hold k _ ho hks, b, Nat.lt_succ_of_lt d, e⟩
    · exact ⟨hH, b, Nat.lt_succ_of_lt d, e⟩
    · exact ⟨hH, reStamp_ok b rfl rfl, Nat.lt_succ_self _, fun _ hb => absurd hb (reStamp_ne_alloc _ _)⟩
    · exact ⟨hH, b, Nat.lt_succ_of_lt d, e⟩
  · intro j k oj' ok' hj hk b hb hlt
    obtain ⟨oj, hoj, cj⟩ := cls j oj' hj
    obtain ⟨ok, hok, ck⟩ := cls k ok' hk
    obtain ⟨er, es⟩ := cls_alloc ck hb
    rw [er]
    rcases cls_shape cj with ⟨e1, e2⟩ | e1
    · rw [e1]; rw [e2] at hlt
      exact heap.freshApart j k oj ok hoj hok b es hlt
    · have := heap.objects ok (List.mem_of_getElem? hok)
      have hb' := this.2.2.2 b es
      lia
  · have e : fin.wrote.map (fun k => ((bump fin).obj k).ref) = fin.wrote.map (fun k => (st.obj k).ref) :=
      List.map_congr_left fun k _ => hrefs k
    show Frame c.h₀ h' (fin.wrote.map (fun k => ((bump fin).obj k).ref))
    rw [e]
    refine (Frame.mono_mods heap.frame ?_).trans F ?_
    · intro ρ hρ
      obtain ⟨k, hk, rfl⟩ := List.mem_map.mp hρ
      exact List.mem_map.mpr ⟨k, I.wrote k hk, rfl⟩
    · intro ρ hρ
      obtain ⟨k, hk, rfl⟩ := hM ρ hρ
      obtain ⟨o, o', ho, _, hu⟩ := hall k hk
      rcases hu.2.2.1 with hw | hn
      · exact Or.inl (List.mem_map.mpr ⟨k, hw, rfl⟩)
      · rw [show st.obj k = o from getD_of_get ho]
        exact Or.inr (SObj.new_ref (heap.objects o (List.mem_of_getElem? ho)).2.1 hn)
  · intro i hi
    show (fin.obj i).ref = _
    rw [hrefs i]
    exact heap.paramRef i hi
  · intro i hi hw
    have hw' : i ∉ st.wrote := fun h => hw (I.wrote i h)
    have e0 := heap.unmodified i hi hw'
    show fin.objs[i]? = _
    cases hk : st.objs[i]? with
    | none =>
      rw [← e0, hk, List.getElem?_eq_none_iff, I.len]
      exact List.getElem?_eq_none_iff.mp hk
    | some o =>
      obtain ⟨o', h1, h2⟩ := I.objs i o hk
      rw [h1, ← e0, hk]
      rcases h2 with rfl | hu
      · rfl
      · rcases hu.2.2.1 with h3 | h3
        · exact absurd h3 hw
        · have e2 := hc.2 i hi
          rw [getD_eq, ← e0, hk] at e2
          simp only [Option.getD_some] at e2
          rw [e2] at h3
          cases h3
  · show c.init.length ≤ fin.objs.length
    rw [I.len]; exact heap.objectCount
  · intro oj' hoj' hlt ρ hρ
    obtain ⟨k, hk⟩ := List.mem_iff_getElem?.mp hoj'
    obtain ⟨o, ho, hcl⟩ := cls k oj' hk
    rcases cls_shape hcl with ⟨e1, _⟩ | e1
    · rw [e1] at hρ
      exact SObj.reach_lt (heap.objects o (List.mem_of_getElem? ho)).1 ρ hρ
    · lia

end Vjl.Logic
