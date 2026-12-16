/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Encoding.Types

namespace Vjl.Logic

theorem SObj.reach_lt {h : Heap} {o : SObj} (H : o.Holds h) : ∀ r ∈ o.reach, r < h.length := by
  cases o with
  | none => intro r hr; cases hr
  | vec e r xs s n =>
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact IsVec.lt H
  | vecvec e r refs xss s n =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact IsVecVec.lt H
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
      have := (IsVecVec.inner_at H hm).lt
      simpa [List.getD_eq_getElem?_getD, hm] using this
  | cell tag r fs s n =>
    intro q hq
    rw [List.mem_singleton.mp hq]
    obtain ⟨ws, hw, _⟩ := H
    exact (List.getElem?_eq_some_iff.mp hw).1

theorem SObj.Holds.congr {h h' : Heap} {o : SObj} (H : o.Holds h)
    (hc : ∀ r ∈ o.reach, h'[r]? = h[r]?) : o.Holds h' := by
  cases o with
  | none => trivial
  | vec e r xs s n =>
    exact ⟨by rw [hc r (List.mem_singleton_self r)]; exact H.1, H.2⟩
  | vecvec e r refs xss s n =>
    refine ⟨by rw [hc r (List.mem_cons_self ..)]; exact H.1, H.2.1, H.2.2.1, ?_⟩
    intro m hm
    have Hm := H.2.2.2 m hm
    have hm' : m < refs.length := by rw [H.2.1]; exact hm
    have hmem : refs.getD m 0 ∈ (SObj.vecvec e r refs xss s n).reach := by
      simp only [SObj.reach, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hm',
        Option.getD_some]
      exact List.mem_cons_of_mem _ (List.getElem_mem hm')
    exact ⟨by rw [hc _ hmem]; exact Hm.1, Hm.2⟩
  | cell tag r fs s n =>
    obtain ⟨ws, hw, he⟩ := H
    exact ⟨ws, by rw [hc r (List.mem_singleton_self r)]; exact hw, he⟩

theorem SObj.Holds.frame {h h' : Heap} {o : SObj} {M : List Nat} (H : o.Holds h) (F : Frame h h' M)
    (hM : ∀ ρ ∈ M, ρ ∉ o.reach) : o.Holds h' :=
  H.congr fun r hr => F.2 r (SObj.reach_lt H r hr) fun hm => hM r hm hr

theorem SObj.apart_iff (o : SObj) (ρ : Nat) : o.apart ρ ↔ ρ ∉ o.reach := by
  cases o with
  | none => simp [SObj.apart, SObj.reach]
  | vec => simp [SObj.apart, SObj.reach]
  | vecvec => simp [SObj.apart, SObj.reach]
  | cell => simp [SObj.apart, SObj.reach]

theorem SObj.ref_mem_reach {o : SObj} (ho : o ≠ .none) : o.ref ∈ o.reach := by
  cases o with
  | none => exact absurd rfl ho
  | vec => exact List.mem_singleton_self _
  | vecvec => exact List.mem_cons_self ..
  | cell => exact List.mem_singleton_self _

theorem St.Rep.objs_holds {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h) :
    ∀ o ∈ st.objs, o.Holds h := fun o ho => (hR.storage.objects o ho).1

theorem SObj.entry_reach {h₀ : Heap} {o : SObj} (H : o.StampOk h₀) (he : o.stamp.isEntry = true) :
    ∀ r ∈ o.reach, r < h₀.length := by
  unfold SObj.StampOk at H
  revert H he
  cases o.stamp <;> simp [Stamp.isEntry]

theorem SObj.new_ref {h₀ : Heap} {o : SObj} (H : o.StampOk h₀) (hn : o.stamp.isNew = true) :
    h₀.length ≤ o.ref := by
  unfold SObj.StampOk at H
  revert H hn
  cases o.stamp <;> simp [Stamp.isNew]

theorem Stamp.bornAfter_eq {s : Stamp} {e : Nat} (H : s.bornAfter e = true) : ∃ b, s = .alloc b ∧ e < b := by
  cases s with
  | alloc b => exact ⟨b, rfl, by simpa [Stamp.bornAfter, Nat.blt_eq] using H⟩
  | _ => cases H

theorem SObj.vec_reach {o : SObj} (H : o.isVec = true) : o.reach = [o.ref] := by
  cases o <;> first | rfl | cases H

theorem distinct_eq {oj ok : SObj} (hj : oj ≠ .none) (hk : ok ≠ .none) :
    distinct oj ok = ((oj.stamp.isEntry && ok.stamp.isNew) || ok.stamp.bornAfter oj.epoch ||
      (oj.isVec && ((ok.stamp.isEntry && oj.stamp.isNew) || oj.stamp.bornAfter ok.epoch)) ||
      differ oj ok) := by
  cases oj <;> cases ok <;> first | rfl | exact absurd rfl hj | exact absurd rfl hk

theorem SObj.Holds.headType {h : Heap} {o : SObj} (H : o.Holds h) {t : HeapType}
    (ht : o.headType = some t) : ∃ ob, h[o.ref]? = some ob ∧ HeapType.ofObj ob = t := by
  cases o <;> simp only [SObj.headType] at ht <;> cases ht
  · exact ⟨_, H.1, rfl⟩
  · exact ⟨_, H.1, rfl⟩
  · obtain ⟨_, hw, _⟩ := H
    exact ⟨_, hw, rfl⟩

theorem SObj.Holds.reachTypes {h : Heap} {o : SObj} (H : o.Holds h) {r : Nat}
    (hr : r ∈ o.reach) : ∃ ob, h[r]? = some ob ∧ HeapType.ofObj ob ∈ o.reachTypes := by
  cases o with
  | none => cases hr
  | vec =>
    rw [List.mem_singleton.mp hr]
    exact ⟨_, H.1, List.mem_singleton_self _⟩
  | cell =>
    rw [List.mem_singleton.mp hr]
    obtain ⟨_, hw, _⟩ := H
    exact ⟨_, hw, List.mem_singleton_self _⟩
  | vecvec e q refs xs s n =>
    rcases List.mem_cons.mp hr with rfl | hr
    · exact ⟨_, H.1, List.mem_cons_self⟩
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hr
      obtain ⟨row, _, _⟩ := IsVecVec.inner_at H hi
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at row
      exact ⟨_, row, List.mem_cons_of_mem _ (List.mem_singleton_self _)⟩

theorem HeapType.beq_refl (t : HeapType) : t.beq t = true := by
  cases t <;> first | exact Ty.beq_refl _ | exact Nat.beq_refl _

theorem differentHeads_sound {h : Heap} {x y : SObj} (Hx : x.Holds h) (Hy : y.Holds h)
    (hd : differentHeads x y = true) : x.ref ≠ y.ref := by
  unfold differentHeads at hd
  split at hd
  · rename_i a b ha hb
    obtain ⟨ox, hx, rfl⟩ := Hx.headType ha
    obtain ⟨oy, hy, rfl⟩ := Hy.headType hb
    intro eq
    rw [eq, hy] at hx
    cases hx
    rw [HeapType.beq_refl] at hd
    cases hd
  · cases hd

theorem differ_sound {h : Heap} {oj ok : SObj} (Hj : oj.Holds h) (Hk : ok.Holds h)
    (hd : differ oj ok = true) : ok.ref ∉ oj.reach := by
  intro hr
  obtain ⟨ob, hlookup, member⟩ := Hj.reachTypes hr
  unfold differ at hd
  split at hd
  · cases hd
  · rename_i t ht
    obtain ⟨ob', same, rfl⟩ := Hk.headType ht
    have eq := Option.some.inj (hlookup.symm.trans same)
    subst ob'
    rw [List.any_eq_true.mpr ⟨_, member, HeapType.beq_refl _⟩] at hd
    cases hd

theorem distinct_sound {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h)
    {j k : Nat} {oj ok : SObj} (hj : st.objs[j]? = some oj) (hk : st.objs[k]? = some ok)
    (hok : ok ≠ .none) (hd : distinct oj ok = true) : ok.ref ∉ oj.reach := by
  have Hj := hR.objs_holds oj (List.mem_of_getElem? hj)
  have Hk := hR.objs_holds ok (List.mem_of_getElem? hk)
  obtain ⟨-, -, h3, h4, -⟩ := hR
  have Oj := (h3 oj (List.mem_of_getElem? hj)).2.1
  have Ok := (h3 ok (List.mem_of_getElem? hk)).2.1
  have hokr := SObj.ref_mem_reach hok
  by_cases hoj : oj = .none
  · subst hoj; simp [SObj.reach]
  rw [distinct_eq hoj hok] at hd
  simp only [Bool.or_eq_true, Bool.and_eq_true] at hd
  rcases hd with (((⟨he, hn⟩ | hb) | ⟨hv, (⟨he, hn⟩ | hb)⟩) | hdf)
  rotate_right
  · exact differ_sound Hj Hk hdf
  · intro hm
    have a := SObj.entry_reach Oj he _ hm
    have b := SObj.new_ref Ok hn
    lia
  · obtain ⟨b, hs, hlt⟩ := Stamp.bornAfter_eq hb
    exact h4 j k oj ok hj hk b hs hlt
  · rw [SObj.vec_reach hv]
    intro hm
    rw [List.mem_singleton.mp hm] at hokr
    have a := SObj.entry_reach Ok he _ hokr
    have b := SObj.new_ref Oj hn
    lia
  · obtain ⟨b, hs, hlt⟩ := Stamp.bornAfter_eq hb
    have := h4 k j ok oj hk hj b hs hlt
    rw [SObj.vec_reach hv]
    intro hm
    rw [List.mem_singleton.mp hm] at hokr
    exact this hokr

end Vjl.Logic
