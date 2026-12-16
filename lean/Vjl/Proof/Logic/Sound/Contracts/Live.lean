/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Contracts.Return
import Vjl.Proof.Logic.Sound.Primitives.Outcomes

namespace Vjl.Logic

namespace SS

theorem msGet_nth {t : Ty} : ∀ {ts : List Ty} {xs : Ty.Ms ts} {i : Nat} {x : t.M},
    msGet t ts xs i = some x → Ty.Ms.nth ts xs i = some ⟨t, x⟩
  | [], _, _, _, h => by simp [msGet] at h
  | t' :: _, (x', _), 0, x, h => by
    simp only [msGet] at h
    split at h
    · rename_i hb
      have e := Ty.eq_of_beq t' t hb
      subst e
      simp only [castT_rfl, Option.some.injEq] at h
      subst h
      rfl
    · cases h
  | _ :: ts, (_, xs), i + 1, _, h => msGet_nth (ts := ts) (xs := xs) (i := i) h

section

variable {σ : Sig} {c₀ : RCtx} {xs₀ : Ty.Ms σ.params} {ms : List MV}

theorem top_objEnc (top : Top0 σ c₀ xs₀ ms) {nv : Nat} {st : St} {env : Env} {h : Heap}
    (hrep : St.Rep (wn c₀ nv) st env h) :
    ∀ k w', Ty.isObj (getD σ.params k .nothing) = true → c₀.args[k]? = some w' → SVal.Enc st.objs (.obj k) w' := by
  intro k w' hob ha
  obtain ⟨m, hm, hmo, hinit, hnp, harg, _⟩ := top_obj top hob
  rw [harg] at ha
  cases ha
  have hH := hrep.storage
  by_cases hw : k ∈ st.wrote
  · obtain ⟨o, ho, hne⟩ := hH.writtenLive k hw
    have href := hH.paramRef k hnp
    simp only [wn] at href
    rw [getD_of_get ho, hinit] at href
    rw [← href]
    exact SObj.enc_of_live ho hne
  · have hu := hH.unmodified k hnp hw
    simp only [wn] at hu
    have hik : c₀.init[k]? = some (mvObj .entry m) := by rw [top.init, List.getElem?_map, hm]; rfl
    rw [hik] at hu
    exact SObj.enc_of_live hu (mvObj_ne hmo)

theorem paramChk_arg (top : Top0 σ c₀ xs₀ ms) {nv : Nat} {st : St} {env : Env} {h : Heap}
    (hrep : St.Rep (wn c₀ nv) st env h) {i : Nat} {v : SVal} {w : Value} {Q : Prop}
    (hev : SVal.Enc st.objs v w) (hc : paramChk σ xs₀ st i v = some Q) (hQ : Q) : c₀.args[i]? = some w := by
  have hH := hrep.storage
  unfold paramChk at hc
  split at hc
  · rename_i k hob
    split at hc
    · rename_i hb
      have e := beq_true_iff.1 hb
      subst e
      obtain ⟨o, hk, _, rfl⟩ := SObj.enc_live hev
      obtain ⟨m, _, _, hinit, hnp, harg, _⟩ := top_obj top hob
      have href := hH.paramRef k hnp
      simp only [wn] at href
      rw [getD_of_get hk, hinit] at href
      rw [harg, href]
    · cases hc
  · cases hc
  · rename_i hob
    have hob' : Ty.isObj (getD σ.params i .nothing) = false := by simpa using hob
    have hp : (getD σ.params i .nothing).isPure = true := isObj_false_pure hob'
    split at hc
    · rename_i x _ hx
      simp only [Option.some.injEq] at hc
      subst hc
      obtain ⟨r, w', _, harg, hh⟩ := nth_of_mvsHold top.holds (msGet_nth hx)
      have hw' := (Ty.holds_pure hp).1 (holdT_holds hh)
      have he0 : SVal.Enc st.objs (mvVal i ⟨_, x, Ty.noRef _⟩) w' := by
        rw [mvVal_pure hob', hw'.1]
        exact Ty.sval_enc _ _ x hw'.2
      have he := nestPatch_enc (base := σ.nreal) (top_objEnc top hrep) harg σ.nest 0
        (fun j r p h hr => by simpa using top.nest j r p h hr) he0
      rw [hQ] at hev
      rw [harg, SVal.Enc.func hev he]
    · cases hc
    · split at hc
      · rename_i y x hy hx
        simp only [Option.some.injEq] at hc
        subst hc
        have hw := (Ty.holds_pure hp).1 (Ty.ofSVal_holds (fun o ho => (hH.objects o ho).1) _ hy hev)
        obtain ⟨r, w', _, harg, hh⟩ := nth_of_mvsHold top.holds (msGet_nth hx)
        have hw' := (Ty.holds_pure hp).1 (holdT_holds hh)
        rw [harg, hw.1, hw'.1, hQ]
      · cases hc

theorem liveOf_holds (top : Top0 σ c₀ xs₀ ms) {nv : Nat} {st : St} {env : Env} {h : Heap}
    (hrep : St.Rep (wn c₀ nv) st env h) :
    ∀ (live : List (Nat × String × Live)) (ys : Ty.Ms (Live.tys live)) (P : Prop),
      liveOf σ xs₀ st live = some (ys, P) → P → Live.Holds c₀.h₀ h c₀.args env live ys
  | [], _, _, _, _ => trivial
  | (slot, _, .param i) :: rest, ys, P, hl, hP => by
    have hregs := hrep.registers
    simp only [liveOf] at hl
    split at hl
    · rename_i v ys' P' hv hr
      split at hl
      · rename_i Q hq
        simp only [Option.some.injEq] at hl
        obtain ⟨rfl, rfl⟩ := hl
        obtain ⟨w, hw, he⟩ := hregs slot v hv
        exact ⟨by rw [hw, paramChk_arg top hrep he hq hP.1], liveOf_holds top hrep rest _ P' hr hP.2⟩
      · cases hl
    · cases hl
  | (slot, _, .val t) :: rest, (y, ys), P, hl, hP => by
    have hregs := hrep.registers
    have hH := hrep.storage
    simp only [liveOf] at hl
    split at hl
    · rename_i v hv
      split at hl
      · rename_i y' ys' P' hy hr
        simp only [Option.some.injEq] at hl
        obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hl
        obtain ⟨w, hw, he⟩ := hregs slot v hv
        exact ⟨⟨w, hw, Ty.ofSVal_holds (fun o ho => (hH.objects o ho).1) _ hy he⟩,
          liveOf_holds top hrep rest _ _ hr hP⟩
      · cases hl
    · cases hl
  | (slot, _, .fresh t) :: rest, (y, ys), P, hl, hP => by
    have hregs := hrep.registers
    have hH := hrep.storage
    simp only [liveOf] at hl
    split at hl
    · rename_i k hv
      split at hl
      · rename_i y' ys' P' hy hr
        obtain ⟨w, hw, he⟩ := hregs slot _ hv
        obtain ⟨o, hk, _, rfl⟩ := SObj.enc_live he
        have hhold := Ty.ofSVal_holds (fun o ho => (hH.objects o ho).1) _ hy he
        have hs := (hH.objects o (List.mem_of_getElem? hk)).2.1
        split at hl
        · rename_i hnew
          simp only [Option.some.injEq] at hl
          obtain ⟨⟨rfl, rfl⟩, rfl⟩ := hl
          refine ⟨⟨o.ref, hw, ?_, hhold⟩, liveOf_holds top hrep rest _ _ hr hP⟩
          simp only [St.obj, getD_of_get hk] at hnew
          unfold SObj.StampOk at hs
          revert hs hnew
          cases o.stamp <;> simp [Stamp.isNew, wn]
        · simp only [Option.some.injEq] at hl
          obtain ⟨_, rfl⟩ := hl
          exact hP.1.elim
      · cases hl
    · cases hl

end

theorem live_unique {h₀ h : Heap} {args : List Value} {env : Env} :
    ∀ (live : List (Nat × String × Live)) (ys ys' : Ty.Ms (Live.tys live)),
      Live.Holds h₀ h args env live ys → Live.Holds h₀ h args env live ys' → ys = ys'
  | [], (), (), _, _ => rfl
  | (_, _, .param _) :: rest, ys, ys', h1, h2 => live_unique rest ys ys' h1.2 h2.2
  | (_, _, .val _) :: rest, (y, ys), (y', ys'), ⟨⟨w, hw, hy⟩, h1⟩, ⟨⟨w', hw', hy'⟩, h2⟩ => by
    rw [hw] at hw'
    cases hw'
    rw [Ty.Holds.unique hy hy', live_unique rest ys ys' h1 h2]
  | (_, _, .fresh _) :: rest, (y, ys), (y', ys'), ⟨⟨r, hw, _, hy⟩, h1⟩, ⟨⟨r', hw', _, hy'⟩, h2⟩ => by
    rw [hw] at hw'
    cases hw'
    rw [Ty.Holds.unique hy hy', live_unique rest ys ys' h1 h2]

theorem modTys_length (σ : Sig) : σ.modTys.length = σ.mods.length := by
  simp [Sig.modTys, map]

theorem agree_unique {σ : Sig} {xs₀ xs₀' : Ty.Ms σ.params} {cur cur' : Ty.Ms σ.modTys} {xs : Ty.Ms σ.params}
    (h1 : σ.Agree xs₀ cur xs) (h2 : σ.Agree xs₀' cur' xs) : cur = cur' := by
  apply nth_ext
  intro j hj
  rw [modTys_length] at hj
  have hi : σ.mods[j]? = some σ.mods[j] := List.getElem?_eq_getElem hj
  rw [← h1.2 j _ hi, h2.2 j _ hi]

theorem nth_none_of {ts : List Ty} {xs ys : Ty.Ms ts} {i : Nat} (h : Ty.Ms.nth ts xs i = none) :
    Ty.Ms.nth ts ys i = none := by
  rcases Nat.lt_or_ge i ts.length with hi | hi
  · obtain ⟨x, hx⟩ := nth_some xs hi
    rw [hx] at h; cases h
  · exact nth_none hi

theorem ofObj_entry : ∀ {m : MV}, Ty.isObj m.ty = true → Ty.ofObj m.ty (mvObj .entry m) = some m.val
  | ⟨.vec e, x, r⟩, _ => SObj.vecAs_vec e r x .entry 0
  | ⟨.vecvec e, x, (r, rs)⟩, _ => SObj.vecvecAs_vecvec e r rs x .entry 0
  | ⟨.int _, _, _⟩, h => by cases h
  | ⟨.big, _, _⟩, h => by cases h
  | ⟨.bool, _, _⟩, h => by cases h
  | ⟨.float, _, _⟩, h => by cases h
  | ⟨.str, _, _⟩, h => by cases h
  | ⟨.nothing, _, _⟩, h => by cases h
  | ⟨.sym _, _, _⟩, h => by cases h
  | ⟨.tagged _ _, _, _⟩, h => by cases h
  | ⟨.raw, _, _⟩, h => by cases h
  | ⟨.tuple _, _, _⟩, h => by cases h
  | ⟨.struct _ _, _, _⟩, h => by cases h
  | ⟨.list _, _, _⟩, h => by cases h
  | ⟨.mstruct g fs, x, r⟩, _ => by
    simp only [mvObj, Ty.ofObj, SObj.cellAs, Nat.beq_refl]
    exact Ty.ofSValsP_svals fs x

theorem unwritten_cur {σ : Sig} {c₀ : RCtx} {xs₀ : Ty.Ms σ.params} {ms : List MV} (top : Top0 σ c₀ xs₀ ms)
    {nv : Nat} {st : St} {h : Heap} (hH : St.HeapRep (wn c₀ nv) st h) (hw : allIn σ.mods st.wrote = true)
    {j : Nat} {t : Ty} {x : t.M} (hj : j ∉ σ.mods) (ho : Ty.isObj t = true)
    (hn : Ty.Ms.nth σ.params xs₀ j = some ⟨t, x⟩) : Ty.ofObj t (getD st.objs j .none) = some x := by
  have ht := nth_getD hn
  obtain ⟨m, hm, _, _, hnp, _, _⟩ := top_obj top (by rw [ht]; exact ho)
  have hnw : j ∉ st.wrote := fun h' => hj ((allIn_iff _ _).1 hw j h')
  have he := hH.unmodified j hnp hnw
  simp only [wn] at he
  have hj' : j < ms.length := (List.getElem?_eq_some_iff.1 hm).1
  rw [top.init, List.getElem?_map, hm] at he
  rw [getD_of_get he]
  have hn' := mvs_get top.holds.1 hm
  rw [hn] at hn'
  obtain ⟨mt, mv, mr⟩ := m
  simp only [Option.some.injEq, Sigma.mk.injEq] at hn'
  obtain ⟨rfl, hv⟩ := hn'
  cases hv
  exact ofObj_entry (m := ⟨t, x, mr⟩) ho

theorem holds_same {h₀ h : Heap} {s : Stamp} : ∀ {m : MV}, Ty.isObj m.ty = true →
    (mvObj s m).Holds h₀ → (mvObj s m).Holds h → h[(mvObj s m).ref]? = h₀[(mvObj s m).ref]?
  | ⟨.vec _, _, _⟩, _, h1, h2 => h2.1.trans h1.1.symm
  | ⟨.vecvec _, _, (_, _)⟩, _, h1, h2 => h2.1.trans h1.1.symm
  | ⟨.int _, _, _⟩, h, _, _ => by cases h
  | ⟨.big, _, _⟩, h, _, _ => by cases h
  | ⟨.bool, _, _⟩, h, _, _ => by cases h
  | ⟨.float, _, _⟩, h, _, _ => by cases h
  | ⟨.str, _, _⟩, h, _, _ => by cases h
  | ⟨.nothing, _, _⟩, h, _, _ => by cases h
  | ⟨.sym _, _, _⟩, h, _, _ => by cases h
  | ⟨.tagged _ _, _, _⟩, h, _, _ => by cases h
  | ⟨.raw, _, _⟩, h, _, _ => by cases h
  | ⟨.tuple _, _, _⟩, h, _, _ => by cases h
  | ⟨.struct _ _, _, _⟩, h, _, _ => by cases h
  | ⟨.list _, _, _⟩, h, _, _ => by cases h
  | ⟨.mstruct _ _, _, _⟩, _, ⟨ws, h1, e1⟩, ⟨ws', h2, e2⟩ => by
    simp only [mvObj, SObj.ref]
    rw [h1, h2, SVal.Encs.func e1 e2]

theorem keep_of {σ : Sig} {c₀ : RCtx} {xs₀ : Ty.Ms σ.params} {ms : List MV} (top : Top0 σ c₀ xs₀ ms)
    {nv : Nat} {st : St} {h : Heap} (hH : St.HeapRep (wn c₀ nv) st h) (hw : allIn σ.mods st.wrote = true) :
    σ.Keep c₀.h₀ h c₀.args := by
  intro i e r hi hge harg
  obtain ⟨m, hm, ho, _, hnp, harg', hh0⟩ := top_obj top (by rw [hge]; rfl)
  rw [harg'] at harg
  injection harg with harg
  injection harg with hr
  subst hr
  have hnw : i ∉ st.wrote := fun h' => hi ((allIn_iff _ _).1 hw i h')
  have he := hH.unmodified i hnp hnw
  simp only [wn, top.init, List.getElem?_map, hm, Option.map_some] at he
  exact holds_same ho hh0 (hH.objects _ (List.mem_of_getElem? he)).1

theorem reg_obj_env {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h) {a i : Nat}
    (ha : st.regs.read a = some (.obj i)) :
    ∃ o, st.objs[i]? = some o ∧ o ≠ .none ∧ env.get a = some (.ref o.ref) := by
  obtain ⟨w, hw, he⟩ := hR.registers a _ ha
  cases he with
  | obj ho hv =>
    refine ⟨_, ho, ?_, hw⟩
    rintro rfl
    rcases hv with hv | ⟨_, _, _, _, _, _, hv⟩
    · cases hv
    · cases hv

theorem obj_of_get {st : St} {i : Nat} {o : SObj} (h : st.objs[i]? = some o) : st.obj i = o := by
  simp [St.obj, getD_eq, h]

theorem envApart_of {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h) {n : String}
    (ps : List (Nat × Nat)) (H : apartObl n st ps) : EnvApart env h ps :=
  refsApart_of hR (fun _ _ => reg_obj_env hR) ps H

theorem cut_hyp {C : Ctx} {T : Top} {c₀ : RCtx} {ms : List MV} (top : Top0 C.s.sig c₀ C.xs₀ ms)
    (hTa : C.s.sig.full T.args = c₀.args) (hTh : T.h = c₀.h₀) : CutHyp C T c₀ := by
  intro c bound hs st env h hrep H
  simp only [TCut.toCut]
  rw [hTa, hTh]
  have hH := hrep.storage
  unfold cutObl at H
  split at H
  · exact H.elim
  rename_i hw
  split at H
  · rename_i hb hn
    split at H
    · rename_i cur ys P hmc hlo
      obtain ⟨hP, hinv, hframe, hmeas, hap⟩ := H
      have hobjs : ∀ o ∈ st.objs, o.Holds h := fun o ho => (hH.objects o ho).1
      have hex : ∀ j t x, Ty.Ms.nth C.s.sig.params C.xs₀ j = some ⟨t, x⟩ →
          ∃ y, cur1 st.objs t (0 + j) x = some y := by
        intro j t x hn
        rw [Nat.zero_add]
        cases ho : Ty.isObj t with
        | false => exact ⟨x, cur1_pure ho⟩
        | true =>
          rw [cur1_obj ho]
          by_cases hjm : j ∈ C.s.sig.mods
          · obtain ⟨j', hj', e⟩ := List.getElem_of_mem hjm
            obtain ⟨y, hy, _⟩ := modCur_get _ cur hmc j' j (by rw [List.getElem?_eq_getElem hj', e])
            have ht := nth_getD hn
            subst ht
            exact ⟨y, hy⟩
          · exact ⟨x, unwritten_cur top hH hw hjm ho hn⟩
      obtain ⟨xs, hxs⟩ := curAll_some _ 0 _ hex
      have hxsH := curAll_holds hobjs _ 0 _ _ _ xs top.holds (ref_hyp top hH) hxs
      have hagree : C.s.sig.Agree C.xs₀ cur xs := by
        refine ⟨fun i hi => ?_, fun j i hj => ?_⟩
        · cases hn : Ty.Ms.nth C.s.sig.params C.xs₀ i with
          | none => exact nth_none_of hn
          | some p =>
            obtain ⟨t, x⟩ := p
            refine curAll_nth _ 0 _ _ hxs i t x x hn ?_
            rw [Nat.zero_add]
            cases ho : Ty.isObj t with
            | false => exact cur1_pure ho
            | true => rw [cur1_obj ho]; exact unwritten_cur top hH hw hi ho hn
        · obtain ⟨y, hy, hc⟩ := modCur_get _ cur hmc j i hj
          obtain ⟨x, hx⟩ := nth_some C.xs₀ (isObj_getD (ofObj_isObj hy))
          exact (curAll_nth _ 0 _ _ hxs i _ x y hx
            (by rw [Nat.zero_add, cur1_obj (ofObj_isObj hy)]; exact hy)).trans hc.symm
      have hS : c.State c₀.args c₀.h₀ env h C.xs₀ cur ys :=
        ⟨mvsHold_holdsAll top.holds, ⟨xs, hxsH, hagree⟩, liveOf_holds top hrep _ ys P hlo hP,
          Nat.le_trans (Nat.le_of_ble_eq_true hn) hrep.registerCount, hH.heapSize, frame_of top hH hw,
          keep_of top hH hw⟩
      refine ⟨(beqNs_iff _ _).1 hb, ⟨C.xs₀, cur, ys, hS, hinv, hframe, envApart_of hrep _ hap⟩,
        ⟨_, C.xs₀, cur, ys, hS, rfl⟩, ?_⟩
      rintro m b ⟨xs₀', cur', ys', ⟨h1, ⟨xs', h2, h3⟩, h4, -⟩, rfl⟩ hbd
      obtain rfl := Ty.HoldsAll.unique h1 (mvsHold_holdsAll top.holds)
      obtain rfl := Ty.HoldsAll.unique h2 hxsH
      obtain rfl := agree_unique h3 hagree
      obtain rfl := live_unique _ _ _ h4 (liveOf_holds top hrep _ ys P hlo hP)
      rw [hbd] at hmeas
      exact hmeas
    · exact H.elim
  · exact H.elim

end SS

end Vjl.Logic
