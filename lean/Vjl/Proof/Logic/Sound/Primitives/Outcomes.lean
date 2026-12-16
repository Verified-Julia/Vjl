/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Heap.Operations

namespace Vjl.Logic

theorem Out.run_stuck {K : SVal → St → Prop} (H : Out.stuck.run K) : False := H

def SymOk (c : RCtx) (st : St) (env : Env) (K : SVal → St → Prop)
    (r : Option (Value × Heap)) : Prop :=
  ∃ w h', r = some (w, h') ∧
    ∃ v st', st'.regs = st.regs ∧ St.Rep c st' env h' ∧ SVal.Enc st'.objs v w ∧ K v st'

theorem SymOk.pure {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop} {v : SVal}
    {w : Value} (hR : St.Rep c st env h) (he : SVal.Enc st.objs v w) (hK : K v st) :
    SymOk c st env K (some (w, h)) :=
  ⟨w, h, rfl, v, st, rfl, hR, he, hK⟩

theorem aliasOut_run (ok : SObj) (k : Nat) : ∀ (j : Nat) (l : List SObj) (o : Out) (K : SVal → St → Prop),
    (aliasOut ok k j l o).run K →
    (∀ i oj, l[i]? = some oj → j + i ≠ k → distinct oj ok = true ∨ oj.apartS ok) ∧ o.run K
  | _, [], _, _, H => ⟨fun i oj h => by simp at h, H⟩
  | j, oj :: rest, o, K, H => by
    have step : ∀ (H' : (aliasOut ok k (j + 1) rest o).run K)
        (hj : j ≠ k → distinct oj ok = true ∨ oj.apartS ok),
        (∀ i oj', (oj :: rest)[i]? = some oj' → j + i ≠ k → distinct oj' ok = true ∨ oj'.apartS ok) ∧
          o.run K := by
      intro H' hj
      obtain ⟨A, B⟩ := aliasOut_run ok k (j + 1) rest o K H'
      refine ⟨fun i oj' hi hne => ?_, B⟩
      cases i with
      | zero => simp at hi; subst hi; exact hj hne
      | succ i => exact A i oj' (by simpa using hi) (by lia)
    cases hb : Nat.beq j k <;> cases hd : distinct oj ok <;> simp only [aliasOut, hb, hd] at H
    · exact step H.2 fun _ => Or.inr H.1
    · exact step H fun _ => Or.inl hd
    · exact step H fun hne => absurd (Nat.eq_of_beq_eq_true hb) hne
    · exact step H fun _ => Or.inl hd

theorem aliasOne_run (objs : List SObj) (oj : SObj) : ∀ (ks : List Nat) (o : Out) (K : SVal → St → Prop),
    (aliasMany.aliasOne objs oj ks o).run K →
    (∀ k ∈ ks, distinct oj (getD objs k .none) = true ∨ oj.apartS (getD objs k .none)) ∧ o.run K
  | [], _, _, H => ⟨fun _ hk => absurd hk List.not_mem_nil, H⟩
  | k :: ks, o, K, H => by
    cases hd : distinct oj (getD objs k .none) <;> simp only [aliasMany.aliasOne, hd] at H
    · obtain ⟨A, B⟩ := aliasOne_run objs oj ks o K H.2
      refine ⟨fun k' hk' => ?_, B⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact Or.inr H.1
      · exact A k' hk'
    · obtain ⟨A, B⟩ := aliasOne_run objs oj ks o K H
      refine ⟨fun k' hk' => ?_, B⟩
      rcases List.mem_cons.mp hk' with rfl | hk'
      · exact Or.inl hd
      · exact A k' hk'

theorem aliasMany_run (objs : List SObj) (ks : List Nat) :
    ∀ (j : Nat) (l : List SObj) (o : Out) (K : SVal → St → Prop), (aliasMany objs ks j l o).run K →
    (∀ i oj, l[i]? = some oj → j + i ∉ ks → ∀ k ∈ ks,
      distinct oj (getD objs k .none) = true ∨ oj.apartS (getD objs k .none)) ∧ o.run K
  | _, [], _, _, H => ⟨fun i oj h => by simp at h, H⟩
  | j, oj :: rest, o, K, H => by
    cases hm : memN j ks <;> simp only [aliasMany, hm] at H
    · obtain ⟨A, B⟩ := aliasOne_run objs oj ks _ K H
      obtain ⟨C, D⟩ := aliasMany_run objs ks (j + 1) rest o K B
      refine ⟨fun i oj' hi hni => ?_, D⟩
      cases i with
      | zero => simp at hi; subst hi; exact A
      | succ i => exact C i oj' (by simpa using hi) (by rw [show j + 1 + i = j + (i + 1) by lia]; exact hni)
    · obtain ⟨C, D⟩ := aliasMany_run objs ks (j + 1) rest o K H
      refine ⟨fun i oj' hi hni => ?_, D⟩
      cases i with
      | zero => exact absurd ((memN_iff j ks).mp hm) hni
      | succ i => exact C i oj' (by simpa using hi) (by rw [show j + 1 + i = j + (i + 1) by lia]; exact hni)

theorem Ty.enc_ne_ref {e : Ty} (he : Ty.encSafe e = true) : ∀ (x : e.M) (a : Nat), Ty.enc e x ≠ .ref a := by
  induction e using Ty.rec (motive_2 := fun _ => True) with
  | tagged _ _ _ ih => exact ih he
  | _ => first | trivial | (intro x a hx; first | (simp [Ty.enc] at hx; done) | cases he)

theorem SObj.reach_vec {h : Heap} {o : SObj} (H : o.Holds h) (hc : isCell o = false) :
    ∀ r ∈ o.reach, ∃ es element, h[r]? = some (.vec es element) := by
  cases o with
  | none => intro r hr; cases hr
  | vec e r xs s n =>
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact ⟨_, _, H.1⟩
  | vecvec e r refs xss s n =>
    intro q hq
    rcases List.mem_cons.mp hq with rfl | hq
    · exact ⟨_, _, H.1⟩
    · obtain ⟨m, hm, rfl⟩ := List.getElem_of_mem hq
      have := (IsVecVec.inner_at H hm).1
      exact ⟨_, _, by simpa [List.getD_eq_getElem?_getD, hm] using this⟩
  | cell => cases hc

theorem vec_vv_same {h : Heap} {r : Nat} {e e' : Ty} {xs : List e.M} {refs : List Nat}
    {xss : List (List e'.M)} (hs : Ty.encSafe e = true) (H1 : IsVec h r (Ty.enc e) (Ty.ok e) xs e)
    (H2 : IsVecVec h r refs (Ty.enc e') (Ty.ok e') xss e') : xs = [] ∧ xss = [] := by
  have e := H1.1.symm.trans H2.1
  simp only [Option.some.injEq, Obj.vec.injEq] at e
  cases xs with
  | cons y ys =>
    cases refs with
    | nil => simp at e
    | cons a rest =>
      simp only [List.map_cons, List.cons.injEq] at e
      exact absurd e.1.1 (Ty.enc_ne_ref hs y a)
  | nil =>
    cases refs with
    | nil => exact ⟨rfl, List.eq_nil_of_length_eq_zero (by rw [← H2.2.1]; rfl)⟩
    | cons a rest => simp at e

theorem cell_ne_vec {h : Heap} {o : SObj} (ho : o.Holds h) (hc : isCell o = false) {tag : Nat} {r : Nat}
    {fs : List SVal} {s : Stamp} {n : Nat} (hcell : (SObj.cell tag r fs s n).Holds h) : r ∉ o.reach := by
  intro hm
  obtain ⟨es, _, hes⟩ := SObj.reach_vec ho hc r hm
  obtain ⟨ws, hw, _⟩ := hcell
  rw [hw] at hes; cases hes

theorem SObj.apartS_sound {h : Heap} {oj ok : SObj} (hj : oj.Holds h) (hk : ok.Holds h) (H : oj.apartS ok) :
    ok.ref ∉ oj.reach := by
  cases oj with
  | vec e q xs s n =>
    cases ok with
    | vecvec e' r refs xss s' n' =>
      cases hs : Ty.encSafe e <;> simp only [SObj.apartS, hs] at H
      · intro hm; exact H (List.mem_singleton.mp hm)
      · intro hm
        have hq : r = q := List.mem_singleton.mp hm
        subst hq
        obtain ⟨a, b⟩ := vec_vv_same hs hj hk
        rcases H with H | H | H <;> first | contradiction | exact H rfl
    | cell tag r fs s' n' => exact cell_ne_vec hj rfl hk
    | _ => exact (SObj.apart_iff _ _).mp H
  | vecvec e' r' refs' xss' s n =>
    cases ok with
    | vec e r xs s' n' =>
      cases hs : Ty.encSafe e <;> simp only [SObj.apartS, hs] at H
      · exact (SObj.apart_iff (.vecvec e' r' refs' xss' s n) r).mp H
      · intro hm
        rcases List.mem_cons.mp hm with hq | hq
        · subst hq
          obtain ⟨a, b⟩ := vec_vv_same hs hk hj
          rcases H.1 with H | H | H <;> first | contradiction | exact H rfl
        · exact H.2 hq
    | cell tag r fs s' n' => exact cell_ne_vec hj rfl hk
    | _ => exact (SObj.apart_iff _ _).mp H
  | cell tag q fs s n =>
    cases ok with
    | vec e r xs s' n' =>
      intro hm
      have hq : _ = q := List.mem_singleton.mp hm
      obtain ⟨ws, hw, _⟩ := hj
      have h2 := hk.1
      simp only [SObj.ref] at hq
      rw [hq, hw] at h2; cases h2
    | vecvec e r refs xss s' n' =>
      intro hm
      have hq : _ = q := List.mem_singleton.mp hm
      obtain ⟨ws, hw, _⟩ := hj
      have h2 := hk.1
      simp only [SObj.ref] at hq
      rw [hq, hw] at h2; cases h2
    | _ => exact (SObj.apart_iff _ _).mp H
  | none => exact (SObj.apart_iff _ _).mp H

theorem apart_of_alias {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h)
    {j k : Nat} {oj ok : SObj} (hj : st.objs[j]? = some oj) (hk : st.objs[k]? = some ok)
    (hok : ok ≠ .none) (H : distinct oj ok = true ∨ oj.apartS ok) : ok.ref ∉ oj.reach := by
  rcases H with H | H
  · exact distinct_sound hR hj hk hok H
  · exact SObj.apartS_sound (hR.objs_holds oj (List.mem_of_getElem? hj))
      (hR.objs_holds ok (List.mem_of_getElem? hk)) H

theorem map_ref_inj : ∀ {a b : List Nat}, a.map Value.ref = b.map Value.ref → a = b
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.map_cons, List.cons.injEq, Value.ref.injEq] at h
    rw [h.1, map_ref_inj h.2]

theorem refOut_of {h : Heap} {o : SObj} (ho : o.Holds h) (hn : o ≠ .none) (hraw : rawVec o = false)
    {r : Nat} (hap : o.apart r) : RefOut h r o.ref := by
  intro refs element hq
  cases o with
  | none => exact absurd rfl hn
  | vec e q xs s n =>
    have hs : Ty.encSafe e = true := by
      simp only [rawVec] at hraw; cases ht : Ty.encSafe e <;> simp_all [bnot]
    have e1 := ho.1.symm.trans hq
    simp only [Option.some.injEq, Obj.vec.injEq] at e1
    cases xs with
    | nil => cases refs with
      | nil => simp
      | cons _ _ => simp at e1
    | cons y ys => cases refs with
      | nil => simp at e1
      | cons a _ =>
        simp only [List.map_cons, List.cons.injEq] at e1
        exact absurd e1.1.1 (Ty.enc_ne_ref hs y a)
  | vecvec e q rs xss s n =>
    have e1 := ho.1.symm.trans hq
    simp only [Option.some.injEq, Obj.vec.injEq] at e1
    rw [← map_ref_inj e1.1]
    exact hap.2
  | cell tag q fs s n =>
    obtain ⟨ws, hw, _⟩ := ho
    simp only [SObj.ref] at hq
    rw [hw] at hq; cases hq

theorem apart_of_refOut {h : Heap} {o : SObj} (ho : o.Holds h) {r : Nat} (hne : r ≠ o.ref)
    (hout : RefOut h r o.ref) : o.apart r := by
  cases o with
  | none => trivial
  | vec => exact hne
  | vecvec e q rs xss s n => exact ⟨hne, hout rs _ ho.1⟩
  | cell => exact hne

theorem apartOne_sound {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h) {n : String}
    {i j : Nat} {oi oj : SObj} (hi : st.objs[i]? = some oi) (hj : st.objs[j]? = some oj) (hnj : oj ≠ .none)
    (H : apartOne n oi oj) : oi.apart oj.ref := by
  unfold apartOne at H
  split at H
  · rename_i hd
    exact (SObj.apart_iff _ _).2 (distinct_sound hR hi hj hnj hd)
  · exact H

theorem refsApart_of {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h) {n : String}
    {arg : Nat → Option SVal} {val : Nat → Option Value}
    (obj : ∀ a i, arg a = some (.obj i) →
      ∃ o, st.objs[i]? = some o ∧ o ≠ .none ∧ val a = some (.ref o.ref)) :
    ∀ (ps : List (Nat × Nat)), apartOblFor n st arg ps → RefsApart val h ps
  | [], _ => by intro a b hm; cases hm
  | (a, b) :: rest, ⟨H1, H2⟩ => by
    intro x y hm ra rb hx hy
    rcases List.mem_cons.1 hm with e | hm
    · simp only [Prod.mk.injEq] at e
      obtain ⟨rfl, rfl⟩ := e
      split at H1
      · rename_i i j ha hb
        obtain ⟨oi, hoi, hni, hxi⟩ := obj _ _ ha
        obtain ⟨oj, hoj, hnj, hyj⟩ := obj _ _ hb
        rw [hx] at hxi
        rw [hy] at hyj
        simp only [Option.some.injEq, Value.ref.injEq] at hxi hyj
        subst hxi hyj
        simp only [St.obj, getD_of_get hoi, getD_of_get hoj] at H1
        split at H1
        · rename_i hri
          have a1 := apartOne_sound hR hoi hoj hnj H1
          have hne : oj.ref ≠ oi.ref := fun e => (SObj.apart_iff _ _).1 a1 (e ▸ SObj.ref_mem_reach hni)
          exact ⟨hne, refOut_of (hR.objs_holds oi (List.mem_of_getElem? hoi)) hni hri a1⟩
        · exact H1.elim
      · exact H1.elim
    · exact refsApart_of hR obj rest H2 x y hm ra rb hx hy

theorem requireApart_imp {ps : List (Nat × Nat)} {P Q pre : Prop} (h : P → Q) :
    requireApart ps P pre → requireApart ps Q pre := by
  cases ps with
  | nil => exact id
  | cons => exact fun hp => ⟨h hp.1, hp.2⟩

end Vjl.Logic
