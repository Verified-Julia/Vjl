/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Contracts.Cut

namespace Vjl.Logic

namespace SS

theorem holdsAll_of_nth {h : Heap} : ∀ (ts : List Ty) (ws : List Value) (ys : Ty.Ms ts), ws.length = ts.length →
    (∀ j t y, Ty.Ms.nth ts ys j = some ⟨t, y⟩ → ∃ w, ws[j]? = some w ∧ Ty.Holds h t w y) →
    Ty.HoldsAll h ts ws ys
  | [], ws, _, hl, _ => by show ws = []; simpa using hl
  | t :: ts, [], _, hl, _ => by simp at hl
  | t :: ts, w :: ws, (y, ys), hl, H => by
    obtain ⟨w', hw', hh⟩ := H 0 t y rfl
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hw'
    subst hw'
    exact ⟨_, ws, rfl, hh, holdsAll_of_nth ts ws ys (by simpa using hl)
      fun j t' y' hj => by simpa using H (j + 1) t' y' hj⟩

theorem mod_holds {σ : Sig} {h : Heap} {args : List Value} {xs₀ xs : Ty.Ms σ.params} {cur : Ty.Ms σ.modTys}
    (hxs : Ty.HoldsAll h σ.params args xs) (hag : σ.Agree xs₀ cur xs) :
    Ty.HoldsAll h σ.modTys (modArgs args σ.mods) cur := by
  obtain ⟨ms, hms⟩ := holdsAll_mvsHold hxs
  refine holdsAll_of_nth _ _ _ (by rw [modArgs_length, modTys_length]) ?_
  intro j t y hj
  have hjl : j < σ.mods.length := by rw [← modTys_length]; exact nth_lt hj
  have hi : σ.mods[j]? = some σ.mods[j] := List.getElem?_eq_getElem hjl
  have hn := hag.2 j _ hi
  rw [hj] at hn
  obtain ⟨r, w, _, hw, hh⟩ := nth_of_mvsHold hms hn
  refine ⟨w, ?_, holdT_holds hh⟩
  simp [modArgs, hjl, List.getD_eq_getElem?_getD, hw]

theorem state_unique {σ : Sig} {c : TCut σ} {args : List Value} {h₀ h : Heap} {env : Env}
    {xs₀ xs₀' : Ty.Ms σ.params} {cur cur' : Ty.Ms σ.modTys} {ys ys' : Ty.Ms (Live.tys c.live)}
    (h1 : c.State args h₀ env h xs₀ cur ys) (h2 : c.State args h₀ env h xs₀' cur' ys') :
    xs₀ = xs₀' ∧ cur = cur' ∧ ys = ys' := by
  obtain ⟨a1, ⟨xs, b1, c1⟩, d1, -⟩ := h1
  obtain ⟨a2, ⟨xs', b2, c2⟩, d2, -⟩ := h2
  obtain rfl := Ty.HoldsAll.unique b1 b2
  exact ⟨Ty.HoldsAll.unique a1 a2, agree_unique c1 c2, live_unique _ _ _ d1 d2⟩

theorem cutsVC_mem {R : RProg} {A : TAnnot} {f : Nat} {s : TSpec} {fn : RFn} :
    ∀ (cuts : List (Nat × TCut s.sig)), cutsVC R A f s fn cuts → ∀ pc c, (pc, c) ∈ cuts → cutVC R A f s fn pc c
  | [], _, _, _, h => by simp at h
  | (pc', c') :: rest, ⟨H1, H2⟩, pc, c, h => by
    simp only [List.mem_cons, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl⟩ | h
    · exact H1
    · exact cutsVC_mem rest H2 pc c h

theorem nreal_eq {σ : Sig} {args : List Value} {h : Heap} {xs : Ty.Ms σ.params} {ms : List MV}
    (H : MVsHold h σ.params (σ.full args) xs ms) :
    σ.nreal = args.length ∧ σ.gbase = args.length + σ.nest.length ∧
      args.length + σ.nest.length + σ.nglob = σ.params.length := by
  have h1 := H.2.1
  rw [mvs_length H.1, full_length] at h1
  unfold Sig.nreal Sig.gbase
  simp only [len, Nat.sub_eq]
  exact ⟨by lia, by lia, h1⟩

theorem full_glob {σ : Sig} {args : List Value} {j : Nat} (hj : j < σ.nglob) :
    (σ.full args)[args.length + σ.nest.length + j]? = some (.ref j) := by
  have hl : (args ++ nestArgs σ.nest args).length = args.length + σ.nest.length := by
    rw [List.length_append, nestArgs_length]
  rw [full_eq', appendL_eq, appendL_eq, ← List.append_assoc, List.getElem?_append_right (by lia), hl,
    Nat.add_sub_cancel_left, grefsFrom_get 0 _ j hj, Nat.zero_add]

theorem gref_of {h : Heap} {k : Nat} : ∀ {m : MV}, MVHold h (.ref k) m → GRef k m
  | ⟨.mstruct _ _, _, _⟩, H => by
    have e := H.1
    simp only [Value.ref.injEq] at e
    exact e.symm
  | ⟨.vec _, _, _⟩, _ | ⟨.vecvec _, _, _⟩, _ | ⟨.int _, _, _⟩, _ | ⟨.big, _, _⟩, _ | ⟨.bool, _, _⟩, _
  | ⟨.float, _, _⟩, _ | ⟨.str, _, _⟩, _ | ⟨.nothing, _, _⟩, _ | ⟨.sym _, _, _⟩, _ | ⟨.raw, _, _⟩, _
  | ⟨.tagged _ _, _, _⟩, _ | ⟨.tuple _, _, _⟩, _ | ⟨.struct _ _, _, _⟩, _ | ⟨.list _, _, _⟩, _ => trivial

theorem grefs_of {h : Heap} : ∀ (n k : Nat) (ms : List MV) (ws : List Value), ws.length = ms.length →
    (∀ (i : Nat) (m : MV) (w : Value), ms[i]? = some m → ws[i]? = some w → MVHold h w m) →
    (∀ j, n + j < ws.length → ws[n + j]? = some (.ref (k + j))) → GRefs n k ms
  | _, _, [], _, _, _, _ => trivial
  | _, _, _ :: _, [], hl, _, _ => by simp at hl
  | n + 1, k, m :: ms, w :: ws, hl, H, hw => by
    simp only [GRefs]
    refine grefs_of n k ms ws (by simpa using hl) (fun i m' w' h1 h2 => H (i + 1) m' w' (by simpa using h1)
      (by simpa using h2)) (fun j hj => ?_)
    have := hw j (by simp; lia)
    rw [show n + 1 + j = (n + j) + 1 by lia] at this
    simpa using this
  | 0, k, m :: ms, w :: ws, hl, H, hw => by
    simp only [GRefs]
    have h0 := hw 0 (by simp)
    simp only [Nat.add_zero, List.getElem?_cons_zero, Option.some.injEq] at h0
    subst h0
    refine ⟨gref_of (H 0 m _ rfl rfl), grefs_of 0 (k + 1) ms ws (by simpa using hl)
      (fun i m' w' h1 h2 => H (i + 1) m' w' (by simpa using h1) (by simpa using h2)) (fun j hj => ?_)⟩
    have := hw (j + 1) (by simp; lia)
    simp only [Nat.zero_add, List.getElem?_cons_succ] at this ⊢
    rw [this]; congr 2; lia

theorem grefs_full {σ : Sig} {args : List Value} {h : Heap} {xs : Ty.Ms σ.params} {ms : List MV}
    (H : MVsHold h σ.params (σ.full args) xs ms) : GRefs σ.gbase 0 ms := by
  obtain ⟨_, e2, _⟩ := nreal_eq H
  refine grefs_of _ 0 ms _ H.2.1 H.2.2 fun j hj => ?_
  rw [full_length, e2] at *
  rw [Nat.zero_add]
  exact full_glob (by lia)

theorem glob_hyp {C : Ctx} {args : List Value} {ms : List MV} {h : Heap}
    (top : Top0 C.s.sig (ctx0 h (C.s.sig.full args) ms) C.xs₀ ms) :
    GlobHyp C (ctx0 h (C.s.sig.full args) ms) := by
  intro r hr hob
  obtain ⟨m, _, _, hinit, hnp, harg, _⟩ := top_obj top hob
  refine ⟨hnp, ?_⟩
  rw [hinit]
  obtain ⟨_, e2, _⟩ := nreal_eq top.holds
  simp only [ctx0] at harg
  rw [e2, full_glob hr] at harg
  simp only [Option.some.injEq, Value.ref.injEq] at harg
  exact harg.symm

theorem apartHyp_of {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h) :
    ∀ ps, EnvApart env h ps → apartHyp st ps
  | [], _ => trivial
  | (a, b) :: rest, H => by
    refine ⟨?_, apartHyp_of hR rest fun x y hm => H x y (List.mem_cons_of_mem _ hm)⟩
    split
    · rename_i i j ha hb
      obtain ⟨oi, hoi, _, hxi⟩ := reg_obj_env hR ha
      obtain ⟨oj, hoj, _, hyj⟩ := reg_obj_env hR hb
      rw [obj_of_get hoi, obj_of_get hoj]
      obtain ⟨hne, h1⟩ := H a b (List.mem_cons_self ..) _ _ hxi hyj
      exact apart_of_refOut (hR.objs_holds oi (List.mem_of_getElem? hoi)) hne h1
    · trivial

theorem entryPre_of {s : TSpec} {args : List Value} {h : Heap} {xs : Ty.Ms s.sig.params} {ms : List MV}
    (hms : MVsHold h s.sig.params (s.sig.full args) xs ms)
    (hp : requireApart s.sig.apart (RefsApart (fun i => (s.sig.full args)[i]?) h s.sig.apart) (s.pre xs)) :
    entryPre s xs ms := by
  apply requireApart_imp (pre := s.pre xs) _ hp
  intro hap
  have hn := (nreal_eq hms).1
  apply apartHyp_of (entry_rep hms 0 hn)
  intro a b hab ra rb ha hb
  have arg {i : Nat} {r : Nat} (hi : (Env.init 0 args).get i = some (.ref r)) :
      (s.sig.full args)[i]? = some (.ref r) := by
    cases he : args[i]? with
    | none => simp [Env.init, Env.get, he] at hi
    | some w =>
      rw [full_left (List.getElem?_eq_some_iff.mp he).choose, he]
      simpa [Env.init, Env.get, he] using hi
  exact hap a b hab ra rb (arg ha) (arg hb)

theorem band_true {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [band]

end SS

open SS in
theorem SVC.sound_of (hsym : SymSound) (hspec : SpecOutSound) {P : Program} {ext : List Library} {R : RProg}
    {A : TAnnot} {f : Nat} (hR : R.Denotes ext P) (hL : LibsOk A.libs ext) (H : SVC R A f) :
    ∀ s, A.spec f = some s → VC P A.toAnnot f s.toFnSpec := by
  intro s hs
  have hsf : get? A.specs f = some (some s) := by
    unfold TAnnot.spec at hs
    rw [get?]
    cases e : A.specs[f]? with
    | none => rw [e] at hs; cases hs
    | some o => rw [e] at hs; cases o with
      | none => cases hs
      | some s' => cases hs; rfl
  have hspecf : specOf A f = some s := by simp [specOf, hsf]
  unfold SVC at H
  rw [hsf] at H
  cases hfn : get? R.fns f with
  | none => rw [hfn] at H; exact H.elim
  | some fn =>
    rw [hfn] at H
    simp only at H
    split at H
    · rename_i hmods
      obtain ⟨Hentry, Hcuts⟩ := H
      refine ⟨?_, ?_, ?_⟩
      · rintro args h ⟨xs, hxs, _⟩
        exact ⟨_, xs, hxs, rfl⟩
      · rintro args h m ⟨xs, hxs, hpre⟩ ⟨xs', hxs', rfl⟩
        obtain rfl := Ty.HoldsAll.unique hxs' hxs
        obtain ⟨ms, hms⟩ := holdsAll_mvsHold hxs
        have Hseg := bind_elim _ _ _ xs' ms Hentry hms.1 (mvsHold_oks hms) (grefs_full hms) (entryPre_of hms hpre)
        have top : Top0 s.sig (ctx0 h (s.sig.full args) ms) xs' ms :=
          ⟨hms, rfl, rfl, hmods, nestArgs_full (nreal_eq hms).1⟩
        have hrep0 := entry_rep hms fn.nvars (nreal_eq hms).1
        rw [entry_eq hR.1 hfn]
        exact sim ⟨R, A, f, s, xs', s.variant xs'⟩ ⟨f, args, h, A.toAnnot.rank f, s.variant xs'⟩
          (ctx0 h (s.sig.full args) ms) hsym hspec hR hL top.ok (rank_toAnnot A f) rfl hspecf
          (cut_hyp top rfl rfl) (glob_hyp (C := ⟨R, A, f, s, xs', s.variant xs'⟩) top)
          A.fuel f fn.code 0 fn.code false none [] (St.init s.sig ms) _ h _ _ true _ _ _ _ fn.nvars
          ⟨fn, hfn, rfl, rfl, fun _ => rfl, fun e => by cases e⟩ rfl hrep0
          (post_rel top fn.nvars _) (fun _ _ _ _ _ e => e) (fun _ _ => (trivial : True)) Hseg
      · intro pc c hmem args h₀ m₀ hpre hvar env h m hinv hmeas
        rw [cutsOf_toAnnot hspecf] at hmem
        obtain ⟨⟨pc', c'⟩, hmem', heq⟩ := List.mem_map.1 hmem
        simp only [Prod.mk.injEq] at heq
        obtain ⟨rfl, rfl⟩ := heq
        have Hc := cutsVC_mem _ Hcuts pc' c' hmem'
        obtain ⟨xs₀, cur, ys, hS, hinvc, hfr, hap⟩ := hinv
        obtain ⟨xs₀', cur', ys', hS', rfl⟩ := hmeas
        obtain ⟨rfl, rfl, rfl⟩ := state_unique hS hS'
        obtain ⟨xs, hxs, hpre'⟩ := hpre
        obtain rfl := Ty.HoldsAll.unique hxs hS.1
        obtain ⟨xsv, hxsv, rfl⟩ := hvar
        obtain rfl := Ty.HoldsAll.unique hxsv hS.1
        unfold cutVC at Hc
        split at Hc
        · rename_i hchk
          obtain ⟨hnv, hlp⟩ := band_true hchk
          obtain ⟨ms, hms⟩ := holdsAll_mvsHold hS.1
          obtain ⟨xsh, hxsh, hag⟩ := hS.2.1
          obtain ⟨cms, hcms⟩ := holdsAll_mvsHold (mod_holds hxsh hag)
          obtain ⟨lms, hlms⟩ := liveMV_of _ _ hS.2.2.1
          have K1 := bind_elim _ _ _ xsv ms Hc hms.1 (mvsHold_oks hms) (grefs_full hms) (entryPre_of hms hpre')
          have K2 := bind_elim _ _ _ cur cms K1 hcms.1 (mvsHold_oks hcms)
          have K3 := bind_elim _ _ _ ys lms K2 (liveMV_mvs _ _ _ hlms).1 (liveMV_mvs _ _ _ hlms).2 hfr hinvc
          have top : Top0 s.sig (ctx0 h₀ (s.sig.full args) ms) xsv ms :=
            ⟨hms, rfl, rfl, hmods, nestArgs_full (nreal_eq hms).1⟩
          have hrc := cut_rep hS hms (nestArgs_full (nreal_eq hms).1) hcms hlms hmods hlp (Nat.le_of_ble_eq_true hnv)
          have K4 := K3 (apartHyp_of hrc _ hap)
          exact sim ⟨R, A, f, s, xsv, s.variant xsv⟩ ⟨f, args, h₀, A.toAnnot.rank f, s.variant xsv⟩
            (ctx0 h₀ (s.sig.full args) ms) hsym hspec hR hL top.ok (rank_toAnnot A f) rfl hspecf
            (cut_hyp top rfl rfl) (glob_hyp (C := ⟨R, A, f, s, xsv, s.variant xsv⟩) top)
            A.fuel f fn.code (pc' + 1) _ false _ c'.handlers _ env h _ _ true _ _ _ _ fn.nvars
            ⟨fn, hfn, rfl, rfl, fun _ => rfl, fun e => by cases e⟩ rfl
            hrc (post_rel top fn.nvars _) (fun _ _ _ _ _ e => e) (fun _ _ => (trivial : True)) K4
        · exact Hc.elim
    · exact H.elim

end Vjl.Logic
