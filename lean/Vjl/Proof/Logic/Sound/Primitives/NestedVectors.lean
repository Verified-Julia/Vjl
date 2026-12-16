/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.Vectors

namespace Vjl.Logic

theorem Frame.set_self (h : Heap) (r : Nat) (o : Obj) : Frame h (h.set r o) [r] := by
  refine ⟨by simp, fun r' _ hm => ?_⟩
  rw [List.getElem?_set_ne]
  intro e
  exact hm (e ▸ List.mem_singleton_self _)

theorem St.write_get_self {st : St} {k : Nat} {o o' : SObj} (hk : st.objs[k]? = some o) :
    (st.write k o').objs[k]? = some o' := by
  show (setAt st.objs k o')[k]? = some o'
  rw [setAt, List.getElem?_set_self (lt_of_get hk)]

theorem St.Rep.write2 {c : RCtx} {st : St} {env : Env} {h h' : Heap} {k : Nat} {o o' : SObj}
    (hc : c.Ok) (hR : St.Rep c st env h) (hk : st.objs[k]? = some o)
    (href : o'.ref = o.ref) (hne : o' ≠ .none) (hH : o'.Holds h') (F : Frame h h' [o.ref])
    (hS : o'.StampOk c.h₀) (hE : o'.epoch < st.time) (hA : ∀ b, o'.stamp = .alloc b → b = o'.epoch)
    (hP1 : ∀ j oj, j ≠ k → st.objs[j]? = some oj → ∀ b, o'.stamp = .alloc b → oj.epoch < b →
      o'.ref ∉ oj.reach)
    (hP2 : ∀ j ok, j ≠ k → st.objs[j]? = some ok → ∀ b, ok.stamp = .alloc b → o'.epoch < b →
      ok.ref ∉ o'.reach)
    (hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → o.ref ∉ oj.reach) :
    St.Rep c (st.write k o') env h' ∧ ObjsSub st.objs (st.write k o').objs := by
  obtain ⟨registerCount, regs, heap⟩ := hR
  have hkl := lt_of_get hk
  have eobjs : (st.write k o').objs = st.objs.set k o' := rfl
  have hstk : st.obj k = o := getD_of_get hk
  have hget : ∀ (j : Nat) (x : SObj), (st.write k o').objs[j]? = some x →
      (j = k ∧ x = o') ∨ (j ≠ k ∧ st.objs[j]? = some x) := fun j x H => get_set_cases (eobjs ▸ H)
  have hobjref : ∀ i, ((st.write k o').obj i).ref = (st.obj i).ref := by
    intro i
    show (getD (setAt st.objs k o') i .none).ref = (getD st.objs i .none).ref
    rw [getD_eq, getD_eq, setAt]
    by_cases hi : i = k
    · subst hi; rw [List.getElem?_set_self hkl, hk]; exact href
    · rw [List.getElem?_set_ne (Ne.symm hi)]
  have hsub : ObjsSub st.objs (st.write k o').objs := by
    intro j x hj hx
    by_cases hjk : j = k
    · subst hjk
      rw [hk] at hj; cases hj
      exact ⟨o', by rw [eobjs, List.getElem?_set_self hkl], hne, href⟩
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
    · exact ⟨hH, hS, hE, hA⟩
    · obtain ⟨a, b, d, e⟩ := heap.objects x (List.mem_of_getElem? hj)
      refine ⟨a.frame F ?_, b, d, e⟩
      intro ρ hρ
      rw [List.mem_singleton.mp hρ]
      exact hap j x hjk hj
  · intro j i oj ok hj hi b hb hlt
    rcases hget j oj hj with ⟨hj1, hj2⟩ | ⟨hjk, hj'⟩ <;>
      rcases hget i ok hi with ⟨hi1, hi2⟩ | ⟨hik, hi'⟩
    · subst hj2 hi2; rw [← hA b hb] at hlt; exact absurd hlt (Nat.lt_irrefl _)
    · subst hj2; exact hP2 i ok hik hi' b hb hlt
    · subst hi2; exact hP1 j oj hjk hj' b hb hlt
    · exact heap.freshApart j i oj ok hj' hi' b hb hlt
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

theorem reStamp_ok {h₀ : Heap} {o o' : SObj} (H : o.StampOk h₀) (hr : o'.ref = o.ref)
    (hs : o'.stamp = reStamp o.stamp) : o'.StampOk h₀ := by
  unfold SObj.StampOk at H ⊢
  rw [hs, hr]
  revert H
  cases o.stamp <;> simp [reStamp]

theorem reStamp_ne_alloc (s : Stamp) (b : Nat) : reStamp s ≠ .alloc b := by
  cases s <;> simp [reStamp]

variable {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop}

theorem inner_inv (hR : St.Rep c st env h) {e : Ty} {v : SVal} {wv : Value} {q : Nat} {ys : List e.M}
    (hv : SVal.Enc st.objs v wv) (H : innerOf e st v = some (q, ys)) :
    wv = .ref q ∧ IsVec h q (Ty.enc e) (Ty.ok e) ys e := by
  cases v <;> simp only [innerOf] at H <;> try (cases H; done)
  rename_i j
  obtain ⟨_, found, eq⟩ := Option.map_eq_some_iff.mp H
  cases eq
  obtain ⟨_, _, rfl, holds⟩ := obj_inv hR hv
  obtain ⟨r, s, n, obj⟩ := SObj.vecAs_eq found
  rw [obj] at holds ⊢
  exact ⟨rfl, holds⟩

theorem vv_new_ok (hR : St.Rep c st env h) {k : Nat} {o : SObj} (hk : st.objs[k]? = some o) (o' : SObj)
    (hst : o'.stamp = reStamp o.stamp) (hep : o'.epoch = st.time - 1) (hr : o'.ref = o.ref) :
    o'.StampOk c.h₀ ∧ o'.epoch < st.time ∧ (∀ b, o'.stamp = .alloc b → b = o'.epoch) ∧
    (∀ j oj, j ≠ k → st.objs[j]? = some oj → ∀ b, o'.stamp = .alloc b → oj.epoch < b →
      o'.ref ∉ oj.reach) ∧
    (∀ j ok, j ≠ k → st.objs[j]? = some ok → ∀ b, ok.stamp = .alloc b → o'.epoch < b →
      ok.ref ∉ o'.reach) := by
  have ho := hR.storage.objects o (List.mem_of_getElem? hk)
  refine ⟨reStamp_ok ho.2.1 hr hst, by lia, fun b hb => absurd (hst ▸ hb) (reStamp_ne_alloc _ _),
    fun _ _ _ _ b hb => absurd (hst ▸ hb) (reStamp_ne_alloc _ _), ?_⟩
  intro j ok _ hj b hb hlt
  have := (hR.storage.objects ok (List.mem_of_getElem? hj)).2.2
  rw [this.2 b hb, hep] at hlt
  lia

theorem symVVSet_sound (hc : c.Ok) (hR : St.Rep c st env h) {k : Nat} {e : Ty} {r : Nat}
    {refs : List Nat} {xss : List (List e.M)} {s : Stamp} {n : Nat}
    (hk : st.objs[k]? = some (.vecvec e r refs xss s n))
    (hH : IsVecVec h r refs (Ty.enc e) (Ty.ok e) xss e) {v : SVal} {wv : Value} (hv : SVal.Enc st.objs v wv)
    (ti : IntTy) (i : Int) (H : (symVVSet st k e r refs xss s v i).run K) :
    SymOk c st env K (Prim.vecSet [.ref r, wv, .int ti i] h) := by
  have hobj : st.obj k = .vecvec e r refs xss s n := getD_of_get hk
  unfold symVVSet at H
  split at H
  · rename_i q ys hin
    obtain ⟨rfl, hq⟩ := inner_inv hR hv hin
    obtain ⟨hbnd, H⟩ := H
    obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
    rw [hobj] at hal
    have hlen := hH.2.1
    have hbnd' : 1 ≤ i ∧ i ≤ ((refs.map Value.ref).length : Int) := by
      rw [List.length_map, hlen]; exact hbnd
    simp only [Prim.vecSet, hH.1, ite_eq_left hbnd']
    rw [← List.map_set]
    have hm : (i - 1).toNat < refs.length := by rw [hlen]; lia
    have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
      apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
    obtain ⟨a1, a2, a3, a4, a5⟩ := vv_new_ok hR hk
      (.vecvec e r (refs.set (i - 1).toNat q) (xss.set (i - 1).toNat ys) (reStamp s) (st.time - 1)) rfl rfl rfl
    obtain ⟨hR', -⟩ := hR.write2
      (o' := .vecvec e r (refs.set (i - 1).toNat q) (xss.set (i - 1).toNat ys) (reStamp s) (st.time - 1)) hc hk rfl (by intro h; cases h)
      (IsVecVec.set_outer hH hq hm) (Frame.set_self h r _) a1 a2 a3 a4 a5 hap
    refine ⟨_, _, rfl, SVal.obj k, st.write k _, rfl, hR', ?_, hK⟩
    exact SObj.enc_of_live (St.write_get_self hk) (by intro h; cases h)
  · exact H.elim

theorem symVVPush_sound (maxLength : Int) (hc : c.Ok) (hR : St.Rep c st env h) {k : Nat} {e : Ty} {r : Nat}
    {refs : List Nat} {xss : List (List e.M)} {s : Stamp} {n : Nat}
    (hk : st.objs[k]? = some (.vecvec e r refs xss s n))
    (hH : IsVecVec h r refs (Ty.enc e) (Ty.ok e) xss e) {v : SVal} {wv : Value} (hv : SVal.Enc st.objs v wv)
    (H : (symVVPush maxLength st k e r refs xss s v).run K) :
    SymOk c st env K (Prim.vecPush maxLength [.ref r, wv] h) := by
  have hobj : st.obj k = .vecvec e r refs xss s n := getD_of_get hk
  unfold symVVPush at H
  split at H
  · rename_i q ys hin
    obtain ⟨rfl, hq⟩ := inner_inv hR hv hin
    obtain ⟨hbnd, H⟩ := H
    obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
    rw [hobj] at hal
    have hlen := hH.2.1
    have hbnd' : ((refs.map Value.ref).length : Int) < min maxLength IntTy.i64.max := by
      rw [List.length_map, hlen]; exact hbnd
    simp only [Prim.vecPush, hH.1, ite_eq_left hbnd']
    have em : List.map Value.ref refs ++ [Value.ref q] =
        (refs ++ [q]).map Value.ref := by simp
    rw [em]
    have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
      apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
    have hl : IntTy.i64.InRange ((xss.length : Int) + 1) := by
      have hi := Int.lt_of_lt_of_le hbnd (Int.min_le_right maxLength IntTy.i64.max)
      exact ⟨Int.le_trans (by decide : IntTy.i64.min ≤ 0) (by lia), by lia⟩
    obtain ⟨a1, a2, a3, a4, a5⟩ := vv_new_ok hR hk
      (.vecvec e r (refs ++ [q]) (xss ++ [ys]) (reStamp s) (st.time - 1)) rfl rfl rfl
    obtain ⟨hR', -⟩ := hR.write2 (o' := .vecvec e r (refs ++ [q]) (xss ++ [ys]) (reStamp s) (st.time - 1)) hc hk rfl (by intro h; cases h)
      (IsVecVec.push_outer hH hq hl) (Frame.set_self h r _) a1 a2 a3 a4 a5 hap
    refine ⟨_, _, rfl, SVal.obj k, st.write k _, rfl, hR', ?_, hK⟩
    exact SObj.enc_of_live (St.write_get_self hk) (by intro h; cases h)
  · exact H.elim

end Vjl.Logic
