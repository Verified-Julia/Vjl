/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Contracts.Arguments

namespace Vjl.Logic

namespace SS

theorem ref_hyp {σ : Sig} {c₀ : RCtx} {xs₀ : Ty.Ms σ.params} {ms : List MV} (top : Top0 σ c₀ xs₀ ms)
    {nv : Nat} {st : St} {h : Heap} (H : St.HeapRep (wn c₀ nv) st h) :
    ∀ j m, ms[j]? = some m → Ty.isObj m.ty = true → (getD st.objs (0 + j) .none).ref = (mvObj .entry m).ref := by
  intro j m hm _
  have hj : j < ms.length := (List.getElem?_eq_some_iff.1 hm).1
  have href := H.paramRef j (by simp only [wn]; rw [top.np]; exact hj)
  simp only [wn] at href
  rw [Nat.zero_add, href, top.init, getD_map_entry hj]
  simp [List.getElem?_eq_some_iff.1 hm |>.2]

mutual
theorem readReturn_holds {objs : List SObj} {h : Heap} (ho : ∀ o ∈ objs, o.Holds h) :
    ∀ {t} (shape : ReturnShape t) {v w x}, shape.read objs v = some x →
      SVal.Enc objs v w → shape.Holds h w x
  | _, .atom t _ _, _, _, _, hr, hv => Ty.ofSVal_holds ho t hr hv
  | _, .tuple fields, v, _, _, hr, hv => by
    cases v <;> simp only [ReturnShape.read] at hr <;> try (cases hr; done)
    cases hv with
    | tuple hvs => exact ⟨_, rfl, readFields_holds ho fields hr hvs⟩

theorem readFields_holds {objs : List SObj} {h : Heap} (ho : ∀ o ∈ objs, o.Holds h) :
    ∀ {ts} (fields : ReturnFields ts) {vs ws xs}, fields.read objs vs = some xs →
      SVal.Encs objs vs ws → fields.Holds h ws xs
  | _, .nil, _, _, _, hr, hv => by cases hv <;> first | rfl | cases hr
  | _, .cons head tail, _, _, _, hr, hv => by
    cases hv with
    | nil => cases hr
    | cons h ht =>
      simp only [ReturnFields.read] at hr
      split at hr
      · rename_i x xs hx hxs
        cases hr
        exact ⟨_, _, rfl, readReturn_holds ho head hx h, readFields_holds ho tail hxs ht⟩
      · cases hr
end

mutual
theorem freshReturn_of {c : RCtx} {st : St} {h : Heap} (H : St.HeapRep c st h) :
    ∀ {t} (shape : ReturnShape t) {v w}, SVal.Enc st.objs v w →
      shape.freshOk st v = true → shape.Fresh c.h₀.length w
  | _, .atom _ false _, _, _, _, _ => trivial
  | _, .atom _ true _, v, _, hv, hf => by
    cases v <;> simp only [ReturnShape.freshOk] at hf <;> try (cases hf; done)
    obtain ⟨o, hk, _, rfl⟩ := SObj.enc_live hv
    simp only [St.obj, getD_of_get hk] at hf
    refine ⟨o.ref, rfl, ?_⟩
    have hs := (H.objects o (List.mem_of_getElem? hk)).2.1
    unfold SObj.StampOk at hs
    revert hs hf
    cases o.stamp <;> simp [Stamp.isNew]
  | _, .tuple fields, v, _, hv, hf => by
    cases v <;> simp only [ReturnShape.freshOk] at hf <;> try (cases hf; done)
    cases hv with
    | tuple hvs => rintro _ ⟨⟩; exact freshFields_of H fields hvs hf

theorem freshFields_of {c : RCtx} {st : St} {h : Heap} (H : St.HeapRep c st h) :
    ∀ {ts} (fields : ReturnFields ts) {vs ws}, SVal.Encs st.objs vs ws →
      fields.freshOk st vs = true → fields.Fresh c.h₀.length ws
  | _, .nil, _, _, _, _ => trivial
  | _, .cons head tail, _, _, hv, hf => by
    cases hv with
    | nil => cases hf
    | cons h ht =>
      obtain ⟨hf, hfs⟩ := Bool.and_eq_true_iff.mp hf
      exact ⟨freshReturn_of H head h hf, freshFields_of H tail ht hfs⟩
end

theorem post_rel {C : Ctx} {c₀ : RCtx} {ms : List MV} (top : Top0 C.s.sig c₀ C.xs₀ ms) (nv : Nat) (st₀ : St) :
    QRel (wn c₀ nv) st₀ (postQ C) (C.s.rawSpec.post c₀.args c₀.h₀) := by
  intro v st w h env _ hrep hev H
  have hH := hrep.storage
  unfold postQ at H
  split at H
  · exact H.elim
  · rename_i hw
    split at H
    · rename_i cur r hcur hr hf
      exact ⟨C.xs₀, cur, r, mvsHold_holdsAll top.holds,
        curAll_holds (fun o ho => (hH.objects o ho).1) _ 0 _ _ _ cur top.holds (ref_hyp top hH) hcur,
        readReturn_holds (fun o ho => (hH.objects o ho).1) _ hr hev,
        fun hfr => freshReturn_of hH _ hev (by simpa [hfr] using hf), frame_of top hH hw, H⟩
    · exact H.elim
    · exact H.elim

theorem nth_head {t t' : Ty} {ts : List Ty} {x' : t'.M} {xs : Ty.Ms ts} {x : t.M}
    (h : Ty.Ms.nth (t' :: ts) (x', xs) 0 = some ⟨t, x⟩) : ∃ e : t' = t, e ▸ x' = x := by
  simp only [Ty.Ms.nth, Option.some.injEq, Sigma.mk.injEq] at h
  obtain ⟨rfl, h⟩ := h
  exact ⟨rfl, eq_of_heq h⟩

theorem nth_none : ∀ {ts : List Ty} {xs : Ty.Ms ts} {j : Nat}, ts.length ≤ j → Ty.Ms.nth ts xs j = none
  | [], _, _, _ => rfl
  | _ :: _, (_, _), 0, h => by simp at h
  | _ :: ts, (_, xs), j + 1, h => nth_none (ts := ts) (xs := xs) (j := j) (by simpa using h)

theorem nth_some : ∀ {ts : List Ty} (xs : Ty.Ms ts) {j : Nat}, j < ts.length →
    ∃ x, Ty.Ms.nth ts xs j = some ⟨getD ts j .nothing, x⟩
  | [], _, _, h => by simp at h
  | _ :: _, (x, _), 0, _ => ⟨x, rfl⟩
  | _ :: ts, (_, xs), j + 1, h => nth_some (ts := ts) xs (j := j) (by simpa using h)

theorem nth_ext : ∀ {ts : List Ty} {a b : Ty.Ms ts},
    (∀ j, j < ts.length → Ty.Ms.nth ts a j = Ty.Ms.nth ts b j) → a = b
  | [], (), (), _ => rfl
  | _ :: ts, (x, xs), (y, ys), h => by
    have h0 := h 0 (by simp)
    simp only [Ty.Ms.nth, Option.some.injEq, Sigma.mk.injEq, heq_eq_eq, true_and] at h0
    rw [h0, nth_ext (ts := ts) (a := xs) (b := ys) fun j hj => h (j + 1) (by simpa using hj)]

theorem curAll_some {objs : List SObj} : ∀ (ts : List Ty) (k : Nat) (xs : Ty.Ms ts),
    (∀ j t x, Ty.Ms.nth ts xs j = some ⟨t, x⟩ → ∃ y, cur1 objs t (k + j) x = some y) →
    ∃ ys, curAll objs ts k xs = some ys
  | [], _, (), _ => ⟨(), rfl⟩
  | t :: ts, k, (x, xs), h => by
    obtain ⟨y, hy⟩ := h 0 t x rfl
    obtain ⟨ys, hys⟩ := curAll_some ts (k + 1) xs fun j t' x' hj => by
      have := h (j + 1) t' x' hj
      rwa [show k + (j + 1) = k + 1 + j by lia] at this
    refine ⟨(y, ys), ?_⟩
    simp only [curAll, Nat.add_zero] at hy ⊢
    rw [hy, hys]

theorem curAll_nth {objs : List SObj} : ∀ (ts : List Ty) (k : Nat) (xs ys : Ty.Ms ts),
    curAll objs ts k xs = some ys → ∀ j t x y, Ty.Ms.nth ts xs j = some ⟨t, x⟩ →
      cur1 objs t (k + j) x = some y → Ty.Ms.nth ts ys j = some ⟨t, y⟩
  | [], _, _, _, _, _, _, _, _, h, _ => by simp [Ty.Ms.nth] at h
  | t' :: ts, k, (x', xs), (y', ys), hc, 0, t, x, y, hn, hy => by
    obtain ⟨rfl, rfl⟩ := nth_head hn
    simp only [curAll] at hc
    rw [Nat.add_zero] at hy
    rw [hy] at hc
    split at hc
    · rename_i a b e1 e2
      cases e1
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨rfl, -⟩ := hc
      rfl
    · cases hc
  | t' :: ts, k, (x', xs), (y', ys), hc, j + 1, t, x, y, hn, hy => by
    simp only [curAll] at hc
    split at hc
    · rename_i a b e1 e2
      simp only [Option.some.injEq, Prod.mk.injEq] at hc
      obtain ⟨-, rfl⟩ := hc
      exact curAll_nth ts (k + 1) xs b e2 j t x y hn (by rwa [show k + 1 + j = k + (j + 1) by lia])
    · cases hc

theorem modCur_get {params : List Ty} {objs : List SObj} : ∀ (mods : List Nat)
    (cur : Ty.Ms (map (fun i => getD params i .nothing) mods)), modCur params objs mods = some cur →
    ∀ j i, mods[j]? = some i → ∃ y, Ty.ofObj (getD params i .nothing) (getD objs i .none) = some y ∧
      Ty.Ms.nth (map (fun i => getD params i .nothing) mods) cur j = some ⟨getD params i .nothing, y⟩
  | [], _, _, _, _, h => by simp at h
  | m :: ms, (c, cs), hc, j, i, hj => by
    simp only [modCur] at hc
    split at hc
    · rename_i a b e1 e2
      cases hc
      cases j with
      | zero =>
        simp at hj
        subst hj
        exact ⟨_, e1, rfl⟩
      | succ j =>
        simp at hj
        exact modCur_get ms _ e2 j i hj
    · cases hc

theorem ofObj_isObj {t : Ty} {o : SObj} {y : t.M} (h : Ty.ofObj t o = some y) : Ty.isObj t = true := by
  cases t <;> first | rfl | cases h

end SS

end Vjl.Logic
