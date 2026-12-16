/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Contracts.Parameters

namespace Vjl.Logic

namespace SS

theorem mem_objMods (params : List Ty) : ∀ (mods : List Nat) (i : Nat),
    i ∈ objMods params mods ↔ i ∈ mods ∧ Ty.isObj (getD params i .nothing) = true
  | [], _ => by simp [objMods]
  | m :: ms, i => by
    simp only [objMods]
    cases hm : Ty.isObj (getD params m .nothing) with
    | true =>
      simp only [List.mem_cons, mem_objMods params ms i]
      constructor
      · rintro (rfl | ⟨h1, h2⟩)
        · exact ⟨Or.inl rfl, hm⟩
        · exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h1, h2⟩
    | false =>
      simp only [List.mem_cons, mem_objMods params ms i]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨Or.inr h1, h2⟩
      · rintro ⟨rfl | h1, h2⟩
        · rw [hm] at h2; cases h2
        · exact ⟨h1, h2⟩

theorem getD_mapL {α β : Type} (f : α → β) (l : List α) (j : Nat) (d : β) (hj : j < l.length) :
    getD (map f l) j d = f l[j] := by
  rw [getD_eq, map]; simp [hj]

theorem entry_holds_h {h₀ h : Heap} {w : Value} {s : Stamp} :
    ∀ {t : Ty} {x : t.M} {r r' : t.RM}, MVHoldT h₀ w t x r → MVHoldT h w t x r' →
      (∀ e ρ, t = .vecvec e → w = .ref ρ → h[ρ]? = h₀[ρ]?) → (mvObj s ⟨t, x, r⟩).Holds h
  | .vec _, _, _, _, h1, h2, _ => by
    rw [h1.1] at h2
    have e := h2.1
    injection e with e
    rw [e]; exact h2.2
  | .vecvec e, _, (r1, r2), (r1', r2'), h1, h2, hk => by
    have e1 := h1.1.symm.trans h2.1
    injection e1 with e1
    subst e1
    have hk' := hk e r1 rfl h1.1
    have e2 := h2.2.1.symm.trans (hk'.trans h1.2.1)
    simp only [Option.some.injEq, Obj.vec.injEq, eq_self, and_true] at e2
    have e3 : r2' = r2 := (List.map_inj_right (fun a b h => by injection h)).mp e2
    subst e3
    exact h2.2
  | .mstruct _ _, _, _, _, h1, h2, _ => by
    rw [h1.1] at h2
    have e := h2.1
    injection e with e
    rw [e]; exact ⟨_, h2.2.1, Ty.svals_encs [] _ _ h2.2.2⟩
  | .int _, _, _, _, _, _, _ => trivial
  | .big, _, _, _, _, _, _ => trivial
  | .bool, _, _, _, _, _, _ => trivial
  | .float, _, _, _, _, _, _ => trivial
  | .str, _, _, _, _, _, _ => trivial
  | .nothing, _, _, _, _, _, _ => trivial
  | .sym _, _, _, _, _, _, _ => trivial
  | .tagged _ _, _, _, _, _, _, _ => trivial
  | .raw, _, _, _, _, _, _ => trivial
  | .tuple _, _, _, _, _, _, _ => trivial
  | .struct _ _, _, _, _, _, _, _ => trivial
  | .list _, _, _, _, _, _, _ => trivial

theorem entry_holds_m {h₀ h : Heap} {w : Value} {s : Stamp} {m : MV} {r' : m.ty.RM}
    (h1 : MVHold h₀ w m) (h2 : MVHoldT h w m.ty m.val r')
    (hk : ∀ e ρ, m.ty = .vecvec e → w = .ref ρ → h[ρ]? = h₀[ρ]?) : (mvObj s m).Holds h := by
  obtain ⟨t, x, r⟩ := m
  exact entry_holds_h h1 h2 hk

theorem good_none {h₀ h : Heap} : Good h₀ h .none := ⟨trivial, trivial, rfl, by simp [SObj.stamp]⟩

section

variable {σ : Sig} {c : TCut σ} {args : List Value} {h₀ h : Heap} {env : Env} {xs₀ : Ty.Ms σ.params}
  {cur : Ty.Ms σ.modTys} {ys : Ty.Ms (Live.tys c.live)} {ms cms : List MV}

theorem pobj_ok (hS : c.State args h₀ env h xs₀ cur ys) (hms : MVsHold h₀ σ.params args xs₀ ms)
    (hcms : MVsHold h σ.modTys (modArgs args σ.mods) cur cms) (hmods : allObj σ.params σ.mods = true)
    {i : Nat} (hi : i < ms.length) :
    Good h₀ h (pobj σ.mods cms i ms[i]) ∧ (pobj σ.mods cms i ms[i]).ref = (mvObj .entry ms[i]).ref ∧
      (Ty.isObj ms[i].ty = true → pobj σ.mods cms i ms[i] ≠ .none) ∧
      (i ∉ σ.mods → pobj σ.mods cms i ms[i] = mvObj .entry ms[i]) := by
  obtain ⟨_, ⟨xs, hxs, hag⟩, _, _, _, _, hkeep⟩ := hS
  have hw : i < args.length := by rw [hms.2.1]; exact hi
  have hm0 := hms.2.2 i ms[i] args[i] (List.getElem?_eq_getElem hi) (List.getElem?_eq_getElem hw)
  have hn0 := mvs_get hms.1 (List.getElem?_eq_getElem hi)
  have hty := nth_getD hn0
  unfold pobj
  cases hx : idxOf i σ.mods with
  | none =>
    have him := idxOf_none hx
    refine ⟨?_, rfl, fun ho => (mvObj_obj hm0 ho).2.1, fun _ => rfl⟩
    cases ho : Ty.isObj ms[i].ty with
    | false => rw [mvObj_pure ho]; exact good_none
    | true =>
      obtain ⟨hr, _⟩ := reach_entry .entry hm0
      obtain ⟨hs, he, ha⟩ := entry_obj .entry (Or.inl rfl) hm0 hr
      refine ⟨?_, hs, he, ha⟩
      have hn1 : Ty.Ms.nth σ.params xs i = some ⟨ms[i].ty, ms[i].val⟩ := by rw [hag.1 i him, hn0]
      obtain ⟨ms', hms'⟩ := holdsAll_mvsHold hxs
      obtain ⟨r', w, _, hw', hh⟩ := nth_of_mvsHold hms' hn1
      rw [List.getElem?_eq_getElem hw] at hw'
      cases hw'
      show (mvObj .entry ms[i]).Holds h
      refine entry_holds_m hm0 hh fun e ρ he hρ => hkeep i e ρ him ?_ ?_
      · rw [hty]; exact he
      · rw [List.getElem?_eq_getElem hw, hρ]
  | some j =>
    have hj := idxOf_some hx
    have hob : Ty.isObj ms[i].ty = true := by
      rw [← hty]; exact (allObj_iff _ _).1 hmods i (List.mem_of_getElem? hj)
    have hjl : j < σ.mods.length := (List.getElem?_eq_some_iff.1 hj).1
    have hcl : j < cms.length := by rw [mvs_length hcms.1, modTys_length]; exact hjl
    have hal : j < (modArgs args σ.mods).length := by rw [modArgs_length]; exact hjl
    have hm1 := hcms.2.2 j cms[j] (modArgs args σ.mods)[j] (List.getElem?_eq_getElem hcl)
      (List.getElem?_eq_getElem hal)
    have hma : (modArgs args σ.mods)[j] = args[i] := by
      simp only [modArgs, List.getElem_map]
      rw [List.getElem?_eq_some_iff.1 hj |>.2]
      simp [List.getD_eq_getElem?_getD, hw]
    rw [hma] at hm1
    have hn1 := mvs_get hcms.1 (List.getElem?_eq_getElem hcl)
    have hty1 := nth_getD hn1
    have hty2 : getD σ.modTys j .nothing = getD σ.params i .nothing := by
      unfold Sig.modTys
      rw [getD_mapL _ _ _ _ hjl, List.getElem?_eq_some_iff.1 hj |>.2]
    have hgd : getD cms j dummyMV = cms[j] := by rw [getD_eq]; simp [hcl]
    dsimp only
    rw [hgd]
    have hteq : ms[i].ty = cms[j].ty := by rw [← hty, ← hty1, hty2]
    obtain ⟨hne, href, hgood⟩ := withContent_ok hteq hob hm0 hm1
    exact ⟨hgood, href, fun _ => hne, fun h' => absurd (List.mem_of_getElem? hj) h'⟩

theorem atCut_eq (σ : Sig) (ms cms lms : List MV) (live : List (Nat × String × Live)) :
    St.atCut σ ms cms live lms = ⟨(liveSt σ ms live lms (len ms)).1,
      appendL (paramObjs σ.mods cms 0 ms) (liveSt σ ms live lms (len ms)).2, objMods σ.params σ.mods, 1⟩ := rfl

theorem cut_rep (hS : c.State args h₀ env h xs₀ cur ys) (hms : MVsHold h₀ σ.params args xs₀ ms)
    (hN : NestArgs σ args)
    (hcms : MVsHold h σ.modTys (modArgs args σ.mods) cur cms) {lms : List MV}
    (hlms : LiveMV h₀ h args env c.live ys lms) (hmods : allObj σ.params σ.mods = true)
    (hlp : liveParamsOk (len σ.params) c.live = true) {nv : Nat} (hnv : nv ≤ c.nvars) :
    St.Rep (wn (ctx0 h₀ args ms) nv) (St.atCut σ ms cms c.live lms) env h := by
  have hS' := hS
  obtain ⟨_, _, _, hcn, hle, hfr, _⟩ := hS'
  rw [atCut_eq, appendL_eq]
  have hlen : ms.length = σ.params.length := mvs_length hms.1
  have hal : args.length = ms.length := hms.2.1
  have hPOl := paramObjs_length σ.mods cms 0 ms
  have hPO : ∀ i (hi : i < ms.length), (paramObjs σ.mods cms 0 ms ++ (liveSt σ ms c.live lms (len ms)).2)[i]? =
      some (pobj σ.mods cms i ms[i]) := by
    intro i hi
    rw [List.getElem?_append_left (by rw [hPOl]; exact hi),
      paramObjs_get σ.mods cms 0 ms i ms[i] (List.getElem?_eq_getElem hi), Nat.zero_add]
  have hlp' : liveParamsOk ms.length c.live = true := by rw [hlen, ← len]; exact hlp
  have hLS := liveSt_ok (σ := σ) (ms := ms) (objs := paramObjs σ.mods cms 0 ms ++ (liveSt σ ms c.live lms (len ms)).2)
    (h₀ := h₀) (h := h) (args := args) (env := env) ?_ hal c.live ys lms (len ms) hlms hlp' ?_
  rotate_left
  · have hM : ∀ i w (hi : i < ms.length), args[i]? = some w →
        SVal.Enc (paramObjs σ.mods cms 0 ms ++ (liveSt σ ms c.live lms (len ms)).2) (mvVal i ms[i]) w := by
      intro i w hi hw
      have hm0 := hms.2.2 i ms[i] w (List.getElem?_eq_getElem hi) hw
      obtain ⟨hgood, href, hne, _⟩ := pobj_ok hS hms hcms hmods hi
      cases ho : Ty.isObj ms[i].ty with
      | false => exact mvVal_pure_enc ho hm0
      | true =>
        obtain ⟨hwr, _, _⟩ := mvObj_obj hm0 ho
        rw [mvVal_obj ho, hwr, ← href]
        exact SObj.enc_of_live (hPO i hi) (hne ho)
    have hO : ∀ k w', Ty.isObj (getD σ.params k .nothing) = true → args[k]? = some w' →
        SVal.Enc (paramObjs σ.mods cms 0 ms ++ (liveSt σ ms c.live lms (len ms)).2) (.obj k) w' := by
      intro k w' hob hw
      have hk : k < ms.length := by rw [hlen]; exact isObj_getD hob
      have hty := nth_getD (mvs_get hms.1 (List.getElem?_eq_getElem hk))
      have := hM k w' hk hw
      rwa [mvVal_obj (by rw [← hty]; exact hob)] at this
    intro i w hi hw
    have hgd : getD ms i dummyMV = ms[i] := by rw [getD_eq]; simp [hi]
    rw [hgd]
    exact nestPatch_enc (base := σ.nreal) hO hw σ.nest 0 (fun j r p h hr => by simpa using hN j r p h hr)
      (hM i w hi hw)
  · intro j o hj
    rw [List.getElem?_append_right (by rw [hPOl, len]; lia), hPOl, len, Nat.add_sub_cancel_left]
    rw [len] at hj
    exact hj
  obtain ⟨hregs, hgood⟩ := hLS
  have hgoodAll : ∀ o ∈ paramObjs σ.mods cms 0 ms ++ (liveSt σ ms c.live lms (len ms)).2, Good h₀ h o := by
    intro o ho
    rcases List.mem_append.1 ho with ho | ho
    · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ho
      have hi' : i < ms.length := by rw [← hPOl]; exact hi
      have := paramObjs_get σ.mods cms 0 ms i ms[i] (List.getElem?_eq_getElem hi')
      rw [List.getElem?_eq_getElem hi, Nat.zero_add] at this
      rw [Option.some.inj this]
      exact (pobj_ok hS hms hcms hmods hi').1
    · exact hgood o ho
  have hmo : ∀ i, i ∈ σ.mods → i ∈ objMods σ.params σ.mods :=
    fun i hi => (mem_objMods _ _ _).2 ⟨hi, (allObj_iff _ _).1 hmods i hi⟩
  refine ⟨Nat.le_trans hnv hcn, ?_, ?_⟩
  · intro i v hv
    exact hregs (i, v) (mem_of_lookup hv)
  · refine ⟨fun o ho => ?_, ?_, hle, ?_, ?_, ?_, ?_, ?_⟩
    · obtain ⟨h1, h2, h3, h4⟩ := hgoodAll o ho
      exact ⟨h1, h2, by rw [h3]; exact Nat.zero_lt_one, fun b hb => absurd hb (h4 b)⟩
    · intro j k oj ok _ hk b hb
      exact absurd hb ((hgoodAll ok (List.mem_of_getElem? hk)).2.2.2 b)
    · refine Frame.mono' hfr ?_
      intro ρ hρ
      unfold Sig.modRefs at hρ
      obtain ⟨i, hi, hiρ⟩ := List.mem_filterMap.1 hρ
      have hob := (allObj_iff _ _).1 hmods i hi
      have hil : i < ms.length := by rw [hlen]; exact isObj_getD hob
      have hw : i < args.length := by rw [hal]; exact hil
      have hm0 := hms.2.2 i ms[i] args[i] (List.getElem?_eq_getElem hil) (List.getElem?_eq_getElem hw)
      have hty := nth_getD (mvs_get hms.1 (List.getElem?_eq_getElem hil))
      obtain ⟨hwr, _, _⟩ := mvObj_obj hm0 (by rw [← hty]; exact hob)
      rw [List.getElem?_eq_getElem hw, hwr] at hiρ
      simp only [Option.some.injEq] at hiρ
      subst hiρ
      refine List.mem_map.2 ⟨i, hmo i hi, ?_⟩
      rw [getD_of_get (hPO i hil)]
      exact (pobj_ok hS hms hcms hmods hil).2.1
    · intro k hk
      obtain ⟨hkm, hob⟩ := (mem_objMods _ _ _).1 hk
      have hil : k < ms.length := by rw [hlen]; exact isObj_getD hob
      have hty := nth_getD (mvs_get hms.1 (List.getElem?_eq_getElem hil))
      exact ⟨_, hPO k hil, (pobj_ok hS hms hcms hmods hil).2.2.1 (by rw [← hty]; exact hob)⟩
    · intro i hi
      simp only [wn, ctx0] at hi ⊢
      rw [getD_of_get (hPO i hi), getD_map_entry hi]
      exact (pobj_ok hS hms hcms hmods hi).2.1
    · intro i hi hnw
      simp only [wn, ctx0] at hi ⊢
      rw [hPO i hi, (pobj_ok hS hms hcms hmods hi).2.2.2 (fun h' => hnw (hmo i h'))]
      simp [hi]
    · simp only [wn, ctx0, List.length_map, List.length_append, hPOl]
      lia

end

end SS

end Vjl.Logic
