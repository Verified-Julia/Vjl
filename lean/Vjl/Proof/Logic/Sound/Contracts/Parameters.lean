/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Contracts.Entry

namespace Vjl.Logic

namespace SS

theorem idxOf_none : ∀ {i : Nat} {mods : List Nat}, idxOf i mods = none → i ∉ mods
  | _, [], _ => by simp
  | i, m :: ms, h => by
    simp only [idxOf] at h
    split at h
    · cases h
    · rename_i hb
      split at h
      · cases h
      · rename_i hn
        intro hm
        rcases List.mem_cons.1 hm with e | hm
        · subst e; rw [Nat.beq_refl] at hb; cases hb
        · exact idxOf_none hn hm

theorem idxOf_some : ∀ {i : Nat} {mods : List Nat} {j : Nat}, idxOf i mods = some j → mods[j]? = some i
  | _, [], _, h => by simp [idxOf] at h
  | i, m :: ms, j, h => by
    simp only [idxOf] at h
    split at h
    · rename_i hb
      cases h
      simp [beq_true_iff.1 hb]
    · split at h
      · rename_i j' hj
        cases h
        simpa using idxOf_some hj
      · cases h

theorem paramObjs_length (mods : List Nat) (cms : List MV) : ∀ (k : Nat) (ms : List MV),
    (paramObjs mods cms k ms).length = ms.length
  | _, [] => rfl
  | k, _ :: ms => by simp [paramObjs, paramObjs_length mods cms (k + 1) ms]

def pobj (mods : List Nat) (cms : List MV) (i : Nat) (m : MV) : SObj :=
  match idxOf i mods with
  | none => mvObj .entry m
  | some j => withContent m (getD cms j dummyMV)

theorem paramObjs_get (mods : List Nat) (cms : List MV) : ∀ (k : Nat) (ms : List MV) (i : Nat) (m : MV),
    ms[i]? = some m → (paramObjs mods cms k ms)[i]? = some (pobj mods cms (k + i) m)
  | _, [], _, _, h => by simp at h
  | k, m' :: ms, 0, m, h => by simp at h; subst h; rfl
  | k, _ :: ms, i + 1, m, h => by
    simp only [paramObjs, List.getElem?_cons_succ]
    rw [paramObjs_get mods cms (k + 1) ms i m (by simpa using h)]
    congr 2
    lia

def Good (h₀ h : Heap) (o : SObj) : Prop :=
  o.Holds h ∧ o.StampOk h₀ ∧ o.epoch = 0 ∧ ∀ b, o.stamp ≠ .alloc b

theorem withContent_ok {h₀ h : Heap} {w : Value} :
    ∀ {m m' : MV}, m.ty = m'.ty → Ty.isObj m.ty = true → MVHold h₀ w m → MVHold h w m' →
      withContent m m' ≠ .none ∧ (withContent m m').ref = (mvObj .entry m).ref ∧ Good h₀ h (withContent m m')
  | ⟨t, x, r⟩, ⟨t', y, r'⟩, ht, ho, hm, hm' => by
    simp only at ht
    subst ht
    cases t with
    | vec e =>
      simp only [MVHold, MVHoldT] at hm hm'
      rw [hm.1] at hm'
      have e1 := hm'.1
      injection e1 with e1
      subst e1
      simp only [withContent, SObj.vecAs_vec, mvObj]
      refine ⟨by simp, rfl, hm'.2, ?_, rfl, by simp [SObj.stamp]⟩
      unfold SObj.StampOk
      simp only [SObj.stamp, SObj.reach, List.mem_singleton]
      rintro q rfl
      exact lt_of_isVec hm.2
    | vecvec e =>
      obtain ⟨r1, r2⟩ := r
      obtain ⟨r1', r2'⟩ := r'
      simp only [MVHold, MVHoldT] at hm hm'
      rw [hm.1] at hm'
      have e1 := hm'.1
      injection e1 with e1
      subst e1
      simp only [withContent, SObj.vecvecAs_vecvec, mvObj]
      exact ⟨by simp, rfl, hm'.2, trivial, rfl, by simp [SObj.stamp]⟩
    | mstruct g fs =>
      simp only [MVHold, MVHoldT] at hm hm'
      rw [hm.1] at hm'
      have e1 := hm'.1
      injection e1 with e1
      subst e1
      simp only [withContent, mvObj]
      refine ⟨by simp, rfl, ⟨_, hm'.2.1, Ty.svals_encs [] _ _ hm'.2.2⟩, ?_, rfl, by simp [SObj.stamp]⟩
      unfold SObj.StampOk
      simp only [SObj.stamp, SObj.reach, List.mem_singleton]
      rintro q rfl
      exact (List.getElem?_eq_some_iff.1 hm.2.1).1
    | _ => cases ho

def modArgs (args : List Value) (mods : List Nat) : List Value := mods.map fun i => args.getD i .nothing

theorem modArgs_length (args : List Value) (mods : List Nat) : (modArgs args mods).length = mods.length := by
  simp [modArgs]

def LiveMV (h₀ h : Heap) (args : List Value) (env : Env) :
    (live : List (Nat × String × Live)) → Ty.Ms (Live.tys live) → List MV → Prop
  | [], _, lms => lms = []
  | (slot, _, .param i) :: rest, ys, lms => env.get slot = args[i]? ∧ LiveMV h₀ h args env rest ys lms
  | (slot, _, .val t) :: rest, (y, ys), lms => ∃ r w lms', lms = ⟨t, y, r⟩ :: lms' ∧ env.get slot = some w ∧
      MVHoldT h w t y r ∧ LiveMV h₀ h args env rest ys lms'
  | (slot, _, .fresh t) :: rest, (y, ys), lms => ∃ r ρ lms', lms = ⟨t, y, r⟩ :: lms' ∧
      env.get slot = some (.ref ρ) ∧ h₀.length ≤ ρ ∧ MVHoldT h (.ref ρ) t y r ∧ LiveMV h₀ h args env rest ys lms'

theorem liveMV_of {h₀ h : Heap} {args : List Value} {env : Env} :
    ∀ (live : List (Nat × String × Live)) (ys : Ty.Ms (Live.tys live)),
      Live.Holds h₀ h args env live ys → ∃ lms, LiveMV h₀ h args env live ys lms
  | [], _, _ => ⟨[], rfl⟩
  | (_, _, .param _) :: rest, ys, ⟨h1, h2⟩ => by
    obtain ⟨lms, hl⟩ := liveMV_of rest ys h2
    exact ⟨lms, h1, hl⟩
  | (_, _, .val _) :: rest, (y, ys), ⟨⟨w, hw, hy⟩, h2⟩ => by
    obtain ⟨lms, hl⟩ := liveMV_of rest ys h2
    obtain ⟨r, hr⟩ := holds_holdT hy
    exact ⟨_, r, w, lms, rfl, hw, hr, hl⟩
  | (_, _, .fresh _) :: rest, (y, ys), ⟨⟨ρ, hw, hle, hy⟩, h2⟩ => by
    obtain ⟨lms, hl⟩ := liveMV_of rest ys h2
    obtain ⟨r, hr⟩ := holds_holdT hy
    exact ⟨_, r, ρ, lms, rfl, hw, hle, hr, hl⟩

theorem liveMV_mvs {h₀ h : Heap} {args : List Value} {env : Env} :
    ∀ (live : List (Nat × String × Live)) (ys : Ty.Ms (Live.tys live)) (lms : List MV),
      LiveMV h₀ h args env live ys lms → MVs (Live.tys live) ys lms ∧ MV.oks lms
  | [], _, _, hl => by cases hl; exact ⟨rfl, trivial⟩
  | (_, _, .param _) :: rest, ys, lms, ⟨_, hl⟩ => liveMV_mvs rest ys lms hl
  | (_, _, .val _) :: rest, (y, ys), _, ⟨r, w, lms', e, _, hr, hl⟩ => by
    subst e
    obtain ⟨h1, h2⟩ := liveMV_mvs rest ys lms' hl
    exact ⟨⟨r, lms', rfl, h1⟩, holds_ok (holdT_holds hr), h2⟩
  | (_, _, .fresh _) :: rest, (y, ys), _, ⟨r, ρ, lms', e, _, _, hr, hl⟩ => by
    subst e
    obtain ⟨h1, h2⟩ := liveMV_mvs rest ys lms' hl
    exact ⟨⟨r, lms', rfl, h1⟩, holds_ok (holdT_holds hr), h2⟩

theorem mvIsObj_obj {s : Stamp} {h : Heap} {w : Value} : ∀ {m : MV}, mvIsObj m = true → MVHold h w m →
    mvObj s m ≠ .none ∧ w = .ref (mvObj s m).ref ∧ (mvObj s m).Holds h
  | ⟨.vec _, _, _⟩, _, H => ⟨by simp [mvObj], H.1, H.2⟩
  | ⟨.vecvec _, _, (_, _)⟩, _, H => ⟨by simp [mvObj], H.1, H.2⟩
  | ⟨.mstruct _ _, _, _⟩, _, H => ⟨by simp [mvObj], H.1, ⟨_, H.2.1, Ty.svals_encs [] _ _ H.2.2⟩⟩
  | ⟨.int _, _, _⟩, h, _ => by cases h
  | ⟨.big, _, _⟩, h, _ => by cases h
  | ⟨.bool, _, _⟩, h, _ => by cases h
  | ⟨.float, _, _⟩, h, _ => by cases h
  | ⟨.str, _, _⟩, h, _ => by cases h
  | ⟨.nothing, _, _⟩, h, _ => by cases h
  | ⟨.sym _, _, _⟩, h, _ => by cases h
  | ⟨.tagged _ _, _, _⟩, h, _ => by cases h
  | ⟨.raw, _, _⟩, h, _ => by cases h
  | ⟨.tuple _, _, _⟩, h, _ => by cases h
  | ⟨.struct _ _, _, _⟩, h, _ => by cases h
  | ⟨.list _, _, _⟩, h, _ => by cases h

theorem mvVal_pure_enc {objs : List SObj} {h : Heap} {w : Value} {k : Nat} :
    ∀ {m : MV}, mvIsObj m = false → MVHold h w m → SVal.Enc objs (mvVal k m) w := by
  intro m ho hm
  have hp := isObj_false_pure ho
  have := (Ty.holds_pure hp).1 (holdT_holds hm)
  obtain ⟨t, x, r⟩ := m
  rw [this.1]
  cases t <;> first | exact Ty.sval_enc _ _ x this.2 | cases ho

theorem liveSt_param (σ : Sig) (ms : List MV) (slot : Nat) (n : String) (i : Nat) (rest : List (Nat × String × Live))
    (lms : List MV) (k : Nat) : liveSt σ ms ((slot, n, .param i) :: rest) lms k =
      ((slot, pval σ i (getD ms i dummyMV)) :: (liveSt σ ms rest lms k).1, (liveSt σ ms rest lms k).2) := rfl

theorem liveSt_val (σ : Sig) (ms : List MV) (slot : Nat) (n : String) (t : Ty) (rest : List (Nat × String × Live))
    (m : MV) (lms : List MV) (k : Nat) : liveSt σ ms ((slot, n, .val t) :: rest) (m :: lms) k =
      match mvIsObj m with
      | true => ((slot, .obj k) :: (liveSt σ ms rest lms (k + 1)).1, mvObj .other m :: (liveSt σ ms rest lms (k + 1)).2)
      | false => ((slot, mvVal 0 m) :: (liveSt σ ms rest lms k).1, (liveSt σ ms rest lms k).2) := by
  simp only [liveSt]; cases mvIsObj m <;> rfl

theorem liveSt_fresh (σ : Sig) (ms : List MV) (slot : Nat) (n : String) (t : Ty) (rest : List (Nat × String × Live))
    (m : MV) (lms : List MV) (k : Nat) : liveSt σ ms ((slot, n, .fresh t) :: rest) (m :: lms) k =
      match mvIsObj m with
      | true => ((slot, .obj k) :: (liveSt σ ms rest lms (k + 1)).1, mvObj .fresh m :: (liveSt σ ms rest lms (k + 1)).2)
      | false => ((slot, mvVal 0 m) :: (liveSt σ ms rest lms k).1, (liveSt σ ms rest lms k).2) := by
  simp only [liveSt]; cases mvIsObj m <;> rfl

theorem mvObj_good {h₀ h : Heap} {w : Value} {s : Stamp} (hs : s = .other ∨ s = .fresh) {m : MV}
    (ho : mvIsObj m = true) (hm : MVHold h w m) (hf : s = .fresh → h₀.length ≤ (mvObj s m).ref) :
    Good h₀ h (mvObj s m) := by
  obtain ⟨t, x, r⟩ := m
  refine ⟨(mvIsObj_obj ho hm).2.2, ?_, ?_, ?_⟩
  · unfold SObj.StampOk
    cases t with
    | vec e => rcases hs with rfl | rfl <;> simp only [mvObj, SObj.stamp] <;> first | trivial | exact hf rfl
    | vecvec e =>
      obtain ⟨r1, r2⟩ := r
      rcases hs with rfl | rfl <;> simp only [mvObj, SObj.stamp] <;> first | trivial | exact hf rfl
    | mstruct g fs => rcases hs with rfl | rfl <;> simp only [mvObj, SObj.stamp] <;> first | trivial | exact hf rfl
    | _ => cases ho
  · cases t with
    | vec e => rfl
    | vecvec e => obtain ⟨r1, r2⟩ := r; rfl
    | mstruct g fs => rfl
    | _ => cases ho
  · intro b
    cases t with
    | vec e => rcases hs with rfl | rfl <;> simp [mvObj, SObj.stamp]
    | vecvec e => obtain ⟨r1, r2⟩ := r; rcases hs with rfl | rfl <;> simp [mvObj, SObj.stamp]
    | mstruct g fs => rcases hs with rfl | rfl <;> simp [mvObj, SObj.stamp]
    | _ => cases ho

theorem liveParamsOk_cons {n slot : Nat} {nm : String} {i : Nat} {rest : List (Nat × String × Live)}
    (h : liveParamsOk n ((slot, nm, .param i) :: rest) = true) : i < n ∧ liveParamsOk n rest = true := by
  simp only [liveParamsOk] at h
  revert h
  cases hb : Nat.blt i n <;> simp [band]
  intro h; exact ⟨Nat.le_of_ble_eq_true hb, h⟩

theorem liveSt_ok {σ : Sig} {ms : List MV} {objs : List SObj} {h₀ h : Heap} {args : List Value} {env : Env}
    (hP : ∀ i w, i < ms.length → args[i]? = some w → SVal.Enc objs (pval σ i (getD ms i dummyMV)) w)
    (hlen : args.length = ms.length) :
    ∀ (live : List (Nat × String × Live)) (ys : Ty.Ms (Live.tys live)) (lms : List MV) (k : Nat),
      LiveMV h₀ h args env live ys lms → liveParamsOk ms.length live = true →
      (∀ j o, (liveSt σ ms live lms k).2[j]? = some o → objs[k + j]? = some o) →
      (∀ p ∈ (liveSt σ ms live lms k).1, ∃ w, env.get p.1 = some w ∧ SVal.Enc objs p.2 w) ∧
        (∀ o ∈ (liveSt σ ms live lms k).2, Good h₀ h o)
  | [], _, _, _, _, _, _ => ⟨by simp [liveSt], by simp [liveSt]⟩
  | (slot, n, .param i) :: rest, ys, lms, k, ⟨hg, hl⟩, hok, hob => by
    rw [liveSt_param] at hob ⊢
    obtain ⟨hi, hok'⟩ := liveParamsOk_cons hok
    obtain ⟨ih1, ih2⟩ := liveSt_ok hP hlen rest ys lms k hl hok' hob
    refine ⟨?_, ih2⟩
    intro p hp
    simp only [List.mem_cons] at hp
    rcases hp with rfl | hp
    · have hw : i < args.length := by rw [hlen]; exact hi
      exact ⟨args[i], by rw [hg, List.getElem?_eq_getElem hw], hP i _ hi (List.getElem?_eq_getElem hw)⟩
    · exact ih1 p hp
  | (slot, n, .val t) :: rest, (y, ys), _, k, ⟨r, w, lms', e, hw, hr, hl⟩, hok, hob => by
    subst e
    simp only [liveParamsOk] at hok
    rw [liveSt_val] at hob ⊢
    cases ho : mvIsObj ⟨t, y, r⟩ with
    | true =>
      simp only [ho] at hob ⊢
      obtain ⟨ih1, ih2⟩ := liveSt_ok hP hlen rest ys lms' (k + 1) hl hok
        (fun j o hj => by rw [show k + 1 + j = k + (j + 1) by lia]; exact hob (j + 1) o (by simpa using hj))
      have hk := hob 0 _ rfl
      obtain ⟨hne, hwr, _⟩ := mvIsObj_obj (s := .other) ho hr
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨w, hw, by rw [hwr]; exact SObj.enc_of_live hk hne⟩
        · exact ih1 p hp
      · intro o ho'
        simp only [List.mem_cons] at ho'
        rcases ho' with rfl | ho'
        · exact mvObj_good (Or.inl rfl) ho hr (fun e => by cases e)
        · exact ih2 o ho'
    | false =>
      simp only [ho] at hob ⊢
      obtain ⟨ih1, ih2⟩ := liveSt_ok hP hlen rest ys lms' k hl hok hob
      refine ⟨?_, ih2⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨w, hw, mvVal_pure_enc ho hr⟩
      · exact ih1 p hp
  | (slot, n, .fresh t) :: rest, (y, ys), _, k, ⟨r, ρ, lms', e, hw, hle, hr, hl⟩, hok, hob => by
    subst e
    simp only [liveParamsOk] at hok
    rw [liveSt_fresh] at hob ⊢
    cases ho : mvIsObj ⟨t, y, r⟩ with
    | true =>
      simp only [ho] at hob ⊢
      obtain ⟨ih1, ih2⟩ := liveSt_ok hP hlen rest ys lms' (k + 1) hl hok
        (fun j o hj => by rw [show k + 1 + j = k + (j + 1) by lia]; exact hob (j + 1) o (by simpa using hj))
      have hk := hob 0 _ rfl
      obtain ⟨hne, hwr, _⟩ := mvIsObj_obj (s := .fresh) ho hr
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [List.mem_cons] at hp
        rcases hp with rfl | hp
        · exact ⟨_, hw, by rw [hwr]; exact SObj.enc_of_live hk hne⟩
        · exact ih1 p hp
      · intro o ho'
        simp only [List.mem_cons] at ho'
        rcases ho' with rfl | ho'
        · refine mvObj_good (Or.inr rfl) ho hr (fun _ => ?_)
          injection hwr with hwr
          rw [← hwr]; exact hle
        · exact ih2 o ho'
    | false =>
      simp only [ho] at hob ⊢
      obtain ⟨ih1, ih2⟩ := liveSt_ok hP hlen rest ys lms' k hl hok hob
      refine ⟨?_, ih2⟩
      intro p hp
      simp only [List.mem_cons] at hp
      rcases hp with rfl | hp
      · exact ⟨_, hw, mvVal_pure_enc ho hr⟩
      · exact ih1 p hp

end SS

end Vjl.Logic
