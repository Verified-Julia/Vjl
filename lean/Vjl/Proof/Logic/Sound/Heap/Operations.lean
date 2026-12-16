/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Heap.Objects

namespace Vjl.Logic

theorem Frame.mono_mods {a b : Heap} {M M' : List Nat} (F : Frame a b M) (hM : ∀ r ∈ M, r ∈ M') :
    Frame a b M' :=
  ⟨F.1, fun r hr hm => F.2 r hr fun h => hm (hM r h)⟩

theorem get_snoc_lt {α : Type u} {l : List α} {k : Nat} (o : α) (hk : k < l.length) :
    (snoc l o)[k]? = l[k]? := by
  rw [snoc, List.getElem?_append_left hk]

theorem get_snoc_len {α : Type u} (l : List α) (o : α) : (snoc l o)[l.length]? = some o := by
  rw [snoc]; simp

theorem get_snoc {α : Type u} {l : List α} {o x : α} {k : Nat} (H : (snoc l o)[k]? = some x) :
    l[k]? = some x ∨ (k = l.length ∧ x = o) := by
  rw [snoc] at H
  by_cases hk : k < l.length
  · rw [List.getElem?_append_left hk] at H; exact Or.inl H
  · rw [List.getElem?_append_right (Nat.le_of_not_lt hk)] at H
    have : k - l.length = 0 := by
      cases h : k - l.length with
      | zero => rfl
      | succ m => rw [h] at H; simp at H
    rw [this] at H
    simp at H
    exact Or.inr ⟨by lia, H.symm⟩

theorem getD_snoc_lt {α : Type u} {l : List α} {k : Nat} (o d : α) (hk : k < l.length) :
    getD (snoc l o) k d = getD l k d := by
  rw [getD_eq, getD_eq, get_snoc_lt o hk]

theorem lt_of_get {α : Type u} {l : List α} {k : Nat} {x : α} (H : l[k]? = some x) : k < l.length :=
  (List.getElem?_eq_some_iff.mp H).1

theorem St.Rep.heap {c : RCtx} {st : St} {env : Env} {h h' : Heap} (hR : St.Rep c st env h)
    (F : Frame h h' []) : St.Rep c st env h' := by
  refine ⟨hR.registerCount, hR.registers, { hR.storage with
    objects := ?_
    heapSize := Nat.le_trans hR.storage.heapSize F.1
    frame := hR.storage.frame.trans_pure F }⟩
  intro o ho
  obtain ⟨holds, stamp, time, allocated⟩ := hR.storage.objects o ho
  exact ⟨holds.frame F (fun _ hm => absurd hm List.not_mem_nil), stamp, time, allocated⟩

theorem St.Rep.bump {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h) :
    St.Rep c (bump st) env h := by
  refine ⟨hR.registerCount, hR.registers, { hR.storage with objects := ?_ }⟩
  intro o ho
  obtain ⟨holds, stamp, time, allocated⟩ := hR.storage.objects o ho
  exact ⟨holds, stamp, Nat.lt_succ_of_lt time, allocated⟩

theorem St.Rep.push {c : RCtx} {st : St} {env : Env} {h : Heap} {o : SObj} (hc : c.Ok)
    (hR : St.Rep c st env h) (hH : o.Holds h) (hS : o.StampOk c.h₀) (hE : o.epoch ≤ st.time)
    (hA : ∀ b, o.stamp = .alloc b → b = o.epoch)
    (hP1 : ∀ oj ∈ st.objs, ∀ b, o.stamp = .alloc b → oj.epoch < b → o.ref ∉ oj.reach)
    (hP2 : ∀ ok ∈ st.objs, ∀ b, ok.stamp = .alloc b → o.epoch < b → ok.ref ∉ o.reach) :
    St.Rep c (st.push o) env h ∧ ObjsSub st.objs (st.push o).objs := by
  obtain ⟨registerCount, regs, heap⟩ := hR
  have hsub : ObjsSub st.objs (st.push o).objs := fun k x hk hx =>
    ⟨x, by rw [show (st.push o).objs = snoc st.objs o from rfl, get_snoc_lt o (lt_of_get hk)]; exact hk,
      hx, rfl⟩
  have hobj : ∀ k, k < st.objs.length → (st.push o).obj k = st.obj k := fun k hk =>
    getD_snoc_lt o _ hk
  refine ⟨⟨registerCount, fun i v hv => ?_, fun x hx => ?_, ?_, heap.heapSize, ?_, ?_, ?_, ?_, ?_⟩, hsub⟩
  · obtain ⟨w, hw, he⟩ := regs i v hv
    exact ⟨w, hw, he.mono hsub⟩
  · rw [show (st.push o).objs = snoc st.objs o from rfl, snoc, List.mem_append,
      List.mem_singleton] at hx
    rcases hx with hx | rfl
    · obtain ⟨a, b, d, e⟩ := heap.objects x hx
      exact ⟨a, b, Nat.lt_succ_of_lt d, e⟩
    · exact ⟨hH, hS, Nat.lt_succ_of_le hE, hA⟩
  · intro j k oj ok hj hk b hb hlt
    rcases get_snoc hj with hj' | ⟨-, ej⟩ <;> rcases get_snoc hk with hk' | ⟨-, ek⟩
    · exact heap.freshApart j k oj ok hj' hk' b hb hlt
    · subst ek; exact hP1 oj (List.mem_of_getElem? hj') b hb hlt
    · subst ej; exact hP2 ok (List.mem_of_getElem? hk') b hb hlt
    · subst ej ek; rw [← hA b hb] at hlt; exact absurd hlt (Nat.lt_irrefl _)
  · have e : st.wrote.map (fun k => ((st.push o).obj k).ref) = st.wrote.map (fun k => (st.obj k).ref) := by
      refine List.map_congr_left fun k hk => ?_
      obtain ⟨x, hx, _⟩ := heap.writtenLive k hk
      rw [hobj k (lt_of_get hx)]
    exact e ▸ heap.frame
  · intro k hk
    obtain ⟨x, hx, hn⟩ := heap.writtenLive k hk
    exact ⟨x, by rw [show (st.push o).objs = snoc st.objs o from rfl, get_snoc_lt o (lt_of_get hx)]; exact hx, hn⟩
  · intro i hi
    change ((st.push o).obj i).ref = _
    rw [hobj i (Nat.lt_of_lt_of_le hi (Nat.le_trans hc.1 heap.objectCount))]
    exact heap.paramRef i hi
  · intro i hi hw
    rw [show (st.push o).objs = snoc st.objs o from rfl,
      get_snoc_lt o (Nat.lt_of_lt_of_le hi (Nat.le_trans hc.1 heap.objectCount))]
    exact heap.unmodified i hi hw
  · exact Nat.le_trans heap.objectCount (by simp [St.push, snoc])

def SObj.SameShape (o o' : SObj) : Prop :=
  o'.ref = o.ref ∧ o'.reach = o.reach ∧ o'.stamp = o.stamp ∧ o'.epoch = o.epoch

theorem SObj.StampOk.shape {h₀ : Heap} {o o' : SObj} (H : o.StampOk h₀) (hs : o.SameShape o') :
    o'.StampOk h₀ := by
  unfold SObj.StampOk at *
  rw [hs.2.2.1, hs.2.1, hs.1]
  exact H

theorem get_set_cases {α : Type u} {l : List α} {k j : Nat} {o x : α} (H : (l.set k o)[j]? = some x) :
    (j = k ∧ x = o) ∨ (j ≠ k ∧ l[j]? = some x) := by
  by_cases hj : j = k
  · subst hj
    rw [List.getElem?_set_self'] at H
    refine Or.inl ⟨rfl, ?_⟩
    cases h : l[j]? <;> rw [h] at H <;> simp at H
    exact H.symm
  · rw [List.getElem?_set_ne (Ne.symm hj)] at H
    exact Or.inr ⟨hj, H⟩

theorem St.Rep.write {c : RCtx} {st : St} {env : Env} {h h' : Heap} {k : Nat} {o o' : SObj}
    (hc : c.Ok) (hR : St.Rep c st env h) (hk : st.objs[k]? = some o)
    (hs : o.SameShape o') (hne : o' ≠ .none) (hH : o'.Holds h') (F : Frame h h' [o.ref])
    (hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → o.ref ∉ oj.reach) :
    St.Rep c (st.write k o') env h' ∧ ObjsSub st.objs (st.write k o').objs := by
  obtain ⟨registerCount, regs, heap⟩ := hR
  have hkl := lt_of_get hk
  have eobjs : (st.write k o').objs = st.objs.set k o' := rfl
  have hstk : st.obj k = o := getD_of_get hk
  have hget : ∀ (j : Nat) (x : SObj), (st.write k o').objs[j]? = some x →
      (j = k ∧ x = o') ∨ (j ≠ k ∧ st.objs[j]? = some x) := fun j x H => get_set_cases (eobjs ▸ H)
  have hold : ∀ (j : Nat) (x : SObj), (st.write k o').objs[j]? = some x → ∃ y : SObj, st.objs[j]? = some y ∧ y.SameShape x := by
    intro j x H
    rcases hget j x H with ⟨rfl, rfl⟩ | ⟨_, H⟩
    · exact ⟨o, hk, hs⟩
    · exact ⟨x, H, rfl, rfl, rfl, rfl⟩
  have hobjref : ∀ i, ((st.write k o').obj i).ref = (st.obj i).ref := by
    intro i
    show (getD (setAt st.objs k o') i .none).ref = (getD st.objs i .none).ref
    rw [getD_eq, getD_eq, setAt]
    by_cases hi : i = k
    · subst hi; rw [List.getElem?_set_self hkl, hk]; exact hs.1
    · rw [List.getElem?_set_ne (Ne.symm hi)]
  have hsub : ObjsSub st.objs (st.write k o').objs := by
    intro j x hj hx
    by_cases hjk : j = k
    · subst hjk
      rw [hk] at hj; cases hj
      exact ⟨o', by rw [eobjs, List.getElem?_set_self hkl], hne, hs.1⟩
    · exact ⟨x, by rw [eobjs, List.getElem?_set_ne (Ne.symm hjk)]; exact hj, hx, rfl⟩
  have hwrote : st.wrote ⊆ (st.write k o').wrote ∧
      (k ∈ (st.write k o').wrote ∨ o.stamp.isNew = true) ∧
      (∀ i, i ∈ (st.write k o').wrote → i ∈ st.wrote ∨ (i = k ∧ o.stamp.isNew = false)) := by
    have ew : (st.write k o').wrote = (match o.stamp.isNew with
        | true => st.wrote
        | false => k :: st.wrote) := by
      show (match (st.obj k).stamp.isNew with
        | true => st.wrote
        | false => k :: st.wrote) = _
      rw [hstk]
    rw [ew]
    cases hn : o.stamp.isNew <;> dsimp only
    · refine ⟨fun x hx => List.mem_cons_of_mem _ hx, Or.inl (List.mem_cons_self ..), ?_⟩
      intro i hi
      rcases List.mem_cons.mp hi with rfl | hi
      · exact Or.inr ⟨rfl, rfl⟩
      · exact Or.inl hi
    · exact ⟨fun x hx => hx, Or.inr rfl, fun i hi => Or.inl hi⟩
  refine ⟨⟨registerCount, fun i v hv => ?_, fun x hx => ?_, ?_, Nat.le_trans heap.heapSize F.1, ?_, ?_, ?_, ?_, ?_⟩, hsub⟩
  · obtain ⟨w, hw, he⟩ := regs i v hv
    exact ⟨w, hw, he.mono hsub⟩
  · obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hx
    rcases hget j x hj with ⟨rfl, rfl⟩ | ⟨hjk, hj⟩
    · obtain ⟨_, b, d, e⟩ := heap.objects o (List.mem_of_getElem? hk)
      refine ⟨hH, b.shape hs, hs.2.2.2 ▸ d, fun b' hb' => ?_⟩
      rw [hs.2.2.1] at hb'
      rw [hs.2.2.2]; exact e b' hb'
    · obtain ⟨a, b, d, e⟩ := heap.objects x (List.mem_of_getElem? hj)
      refine ⟨a.frame F ?_, b, d, e⟩
      intro ρ hρ
      rw [List.mem_singleton.mp hρ]
      exact hap j x hjk hj
  · intro j i oj ok hj hi b hb hlt
    obtain ⟨yj, hyj, sj⟩ := hold j oj hj
    obtain ⟨yi, hyi, si⟩ := hold i ok hi
    rw [si.1, sj.2.1]
    rw [si.2.2.1] at hb
    rw [sj.2.2.2] at hlt
    exact heap.freshApart j i yj yi hyj hyi b hb hlt
  · have e : (st.write k o').wrote.map (fun i => ((st.write k o').obj i).ref) =
        (st.write k o').wrote.map (fun i => (st.obj i).ref) :=
      List.map_congr_left fun i _ => hobjref i
    rw [e]
    refine (Frame.mono_mods heap.frame ?_).trans F ?_
    · intro r hr
      obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hr
      exact List.mem_map.mpr ⟨i, hwrote.1 hi, rfl⟩
    · intro r hr
      rw [List.mem_singleton.mp hr]
      rcases hwrote.2.1 with hw | hn
      · exact Or.inl (List.mem_map.mpr ⟨k, hw, by rw [hstk]⟩)
      · exact Or.inr (SObj.new_ref (heap.objects o (List.mem_of_getElem? hk)).2.1 hn)
  · intro i hi
    rcases hwrote.2.2 i hi with hi | ⟨rfl, _⟩
    · obtain ⟨x, hx, hxn⟩ := heap.writtenLive i hi
      obtain ⟨x', hx', hxn', _⟩ := hsub i x hx hxn
      exact ⟨x', hx', hxn'⟩
    · exact ⟨o', by rw [eobjs, List.getElem?_set_self hkl], hne⟩
  · intro i hi
    rw [hobjref i]
    exact heap.paramRef i hi
  · intro i hi hw
    have hw' : i ∉ st.wrote := fun h => hw (hwrote.1 h)
    by_cases hik : i = k
    · subst hik
      rcases hwrote.2.1 with h1 | h1
      · exact absurd h1 hw
      · have e1 := heap.unmodified i hi hw'
        rw [hk] at e1
        have e2 := hc.2 i hi
        rw [getD_eq, ← e1] at e2
        simp only [Option.getD_some] at e2
        rw [e2] at h1
        cases h1
    · rw [eobjs, List.getElem?_set_ne (Ne.symm hik)]
      exact heap.unmodified i hi hw'
  · show c.init.length ≤ (setAt st.objs k o').length
    rw [setAt, List.length_set]; exact heap.objectCount

end Vjl.Logic
