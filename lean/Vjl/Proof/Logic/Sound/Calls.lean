/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Calls.Representation

namespace Vjl.Logic

theorem Encs.get_rev {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value} {n : Nat} {w : Value},
    SVal.Encs objs vs ws → ws[n]? = some w → ∃ v, vs[n]? = some v ∧ SVal.Enc objs v w
  | _, [], _, _, _, H => by simp at H
  | _, _ :: _, 0, _, .cons hv _, H => by
    simp at H; subst H; exact ⟨_, rfl, hv⟩
  | _, _ :: _, n + 1, _, .cons _ hvs, H => by
    simp only [List.getElem?_cons_succ] at H ⊢
    exact Encs.get_rev hvs H

theorem specOutSound : SpecOutSound := by
  intro c sg lt L vs ws st env h K hlt hc hR hvs H
  unfold specOut at H
  split at H
  · rename_i xs ks e1 e2
    split at H
    · rename_i hn
      obtain ⟨hpre, H⟩ := H
      obtain ⟨hL, H⟩ := hlt xs _ K H
      obtain ⟨halias0, H⟩ := aliasMany_run st.objs ks 0 st.objs _ K H
      have hxs : Ty.HoldsAll h sg.sig.params ws xs := Ty.ofSVals_holds hR.objs_holds _ e1 hvs
      refine ⟨⟨xs, hxs, requireApart_imp (refsApart_of hR (fun a i ha => by
        obtain ⟨w, hw, he⟩ := Encs.get hvs ha
        obtain ⟨hi, hn, rfl, _⟩ := obj_inv hR he
        exact ⟨_, hi, hn, hw⟩) sg.sig.apart) hpre⟩, fun xs' hxs' => (Ty.HoldsAll.unique hxs hxs') ▸ hL, ?_⟩
      rintro w h' ⟨xs₀, xsN, r, H0, HN, Hr, Hfr, F, Hpost⟩
      have e0 : xs₀ = xs := Ty.HoldsAll.unique H0 hxs
      subst xs₀
      have hksobj : ∀ k ∈ ks, st.objs[k]? = some (st.obj k) ∧ st.obj k ≠ .none := by
        intro k hk
        obtain ⟨p, hp⟩ := modObjs_mem e2 k hk
        obtain ⟨w, _, hw⟩ := Encs.get hvs hp
        obtain ⟨a, b, _, _⟩ := obj_inv hR hw
        exact ⟨a, b⟩
      have halias : ∀ j oj, st.objs[j]? = some oj → j ∉ ks → ∀ k ∈ ks, (st.obj k).ref ∉ oj.reach := by
        intro j oj hj hjk k hk
        exact apart_of_alias hR hj (hksobj k hk).1 (hksobj k hk).2
          (halias0 j oj hj (by rw [Nat.zero_add]; exact hjk) k hk)
      have hM : ∀ ρ ∈ sg.sig.modRefs ws, ∃ k ∈ ks, ρ = (st.obj k).ref := by
        intro ρ hρ
        obtain ⟨i, hi, hf⟩ := List.mem_filterMap.mp hρ
        split at hf
        · rename_i r hwi
          cases hf
          obtain ⟨v, hv, he⟩ := Encs.get_rev hvs hwi
          obtain ⟨k, rfl, hk⟩ := modObjs_get e2 i v hv (by rw [Nat.zero_add]; exact (memN_iff _ _).mpr hi)
          obtain ⟨_, _, e, _⟩ := obj_inv hR he
          injection e with e
          exact ⟨k, hk, e⟩
        · cases hf
      have hfr : ∀ j o, st.objs[j]? = some o → j ∉ ks → o.Holds h' := by
        intro j o hj hjk
        refine (hR.objs_holds o (List.mem_of_getElem? hj)).frame F fun ρ hρ hm => ?_
        obtain ⟨k, hk, rfl⟩ := hM ρ hρ
        exact halias j o hj hjk k hk hm
      obtain ⟨rss, hrel⟩ := hrel_exists sg.sig.mods ks hfr sg.sig.params 0 vs ws xs xsN e1 hvs HN hn
      have H2 := havoc_run sg.sig.mods h' K sg.sig.params sg.sig.names 0 ws xs xsN rss _ H hrel HN
      have I0 : UInv st ks h' st.time st :=
        ⟨rfl, rfl, rfl, fun _ h => h, hR.storage.writtenLive, fun k o hk => ⟨o, hk, Or.inl rfl⟩⟩
      obtain ⟨I, -, hall⟩ := updMods_inv st h' ks sg.sig.mods st.time sg.sig.params 0 vs ws xs xsN rss st ks
        I0 e1 hvs HN hrel e2 (fun _ h => h)
      obtain ⟨hR1, -, E1⟩ := rep_of_uinv hc hR F hM halias I hall
      have ht : (bump (updMods sg.sig.mods st.time sg.sig.params 0 vs xsN rss st)).time = st.time + 1 := by
        show (updMods sg.sig.mods st.time sg.sig.params 0 vs xsN rss st).time + 1 = _
        rw [I.time]
      have hb : ReturnEpoch st.time h.length (bump (updMods sg.sig.mods st.time sg.sig.params 0 vs xsN rss st)) :=
        ⟨by rw [ht]; exact Nat.lt_succ_self _, fun o ho => by
          have he := (hR1.storage.objects o ho).2.2.1
          rw [ht] at he
          exact Nat.le_of_lt_succ he, E1⟩
      obtain ⟨v, st', hregs, hR', -, -, henc, hK⟩ :=
        returnShape_sound sg.sig.fresh st.time h.length hc hR.storage.heapSize sg.sig.shape _ _
          hR1 hb w r Hr Hfr H2
      exact ⟨v, st', hregs.trans I.regs, hR', henc, hK Hpost⟩
    · exact H.elim
  · exact H.elim

end Vjl.Logic
