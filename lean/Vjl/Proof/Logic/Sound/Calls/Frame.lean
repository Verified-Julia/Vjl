/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.MutableStructs

namespace Vjl.Logic

def VVHead (h' : Heap) : (t : Ty) → Value → t.M → List (List Nat) → (List (List Nat) → Prop) → Prop
  | .vecvec e, w, y, rss, R =>
    ∃ rs rss', rss = rs :: rss' ∧ (∃ r, w = .ref r ∧ IsVecVec h' r rs (Ty.enc e) (Ty.ok e) y e) ∧ R rss'
  | .vec _, _, _, rss, R => R rss
  | .int _, _, _, rss, R => R rss
  | .big, _, _, rss, R => R rss
  | .bool, _, _, rss, R => R rss
  | .float, _, _, rss, R => R rss
  | .str, _, _, rss, R => R rss
  | .nothing, _, _, rss, R => R rss
  | .sym _, _, _, rss, R => R rss
  | .tagged _ _, _, _, rss, R => R rss
  | .raw, _, _, rss, R => R rss
  | .tuple _, _, _, rss, R => R rss
  | .struct _ _, _, _, rss, R => R rss
  | .list _, _, _, rss, R => R rss
  | .mstruct _ _, _, _, rss, R => R rss

def HRel (mods : List Nat) (h' : Heap) :
    (ts : List Ty) → Nat → List Value → Ty.Ms ts → Ty.Ms ts → List (List Nat) → Prop
  | [], _, _, _, _, rss => rss = []
  | _ :: _, _, [], _, _, _ => False
  | t :: ts, i, w :: ws, (x, xs), (y, ys), rss => match memN i mods with
    | false => y = x ∧ HRel mods h' ts (i + 1) ws xs ys rss
    | true => VVHead h' t w y rss (fun rss' => HRel mods h' ts (i + 1) ws xs ys rss')

theorem havoc_run (mods : List Nat) (h' : Heap) (Q : SVal → St → Prop) :
    ∀ (ts : List Ty) (ns : List String) (i : Nat) (ws : List Value) (xs ys : Ty.Ms ts)
      (rss : List (List Nat)) (K : Ty.Ms ts → List (List Nat) → Out),
    (havoc mods ns ts i xs K).run Q → HRel mods h' ts i ws xs ys rss → Ty.HoldsAll h' ts ws ys → (K ys rss).run Q
  | [], _, _, _, _, ys, rss, K, H, hr, _ => by
    cases ys; simp only [HRel] at hr; subst hr; exact H
  | _ :: _, _, _, [], _, _, _, _, _, hr, _ => hr.elim
  | t :: ts, ns, i, w :: ws, (x, xs), (y, ys), rss, K, H, hr, valid => by
    obtain ⟨_, _, eq, head, tail⟩ := valid
    cases eq
    have range := holds_ok head
    cases hm : memN i mods
    · simp only [HRel, hm] at hr
      obtain ⟨e, hr⟩ := hr
      subst e
      simp only [havoc, hm] at H
      exact havoc_run mods h' Q ts (tailL ns) (i + 1) _ xs ys rss (fun ys rss => K (y, ys) rss) H hr tail
    · cases t <;> simp only [HRel, hm, VVHead] at hr <;> simp only [havoc, hm] at H
      case vecvec e =>
        obtain ⟨rs, rss', rfl, -, hr⟩ := hr
        exact havoc_run mods h' Q ts (tailL ns) (i + 1) _ xs ys rss'
          (fun ys rss => K (y, ys) (rs :: rss)) (H rs y range) hr tail
      all_goals
        exact havoc_run mods h' Q ts (tailL ns) (i + 1) _ xs ys rss
          (fun ys rss => K (y, ys) rss) (H y range) hr tail

theorem nonModOk_cons {mods ks : List Nat} {i : Nat} {v : SVal} {vs : List SVal}
    (H : nonModOk mods ks i (v :: vs) = true) :
    (∀ j, v = .obj j → memN i mods = true ∨ j ∉ ks) ∧ nonModOk mods ks (i + 1) vs = true := by
  cases v with
  | obj j =>
    cases h1 : memN i mods <;> cases h2 : memN j ks <;>
      simp only [nonModOk, band, bor, bnot, h1, h2] at H
    · exact ⟨fun _ e => by cases e; exact Or.inr ((memN_false _ _).mp h2), H⟩
    · cases H
    · exact ⟨fun _ _ => Or.inl rfl, H⟩
    · exact ⟨fun _ _ => Or.inl rfl, H⟩
  | _ => exact ⟨fun _ e => SVal.noConfusion e, H⟩

theorem modObjs_cons {mods : List Nat} {i : Nat} {v : SVal} {vs : List SVal} {ks : List Nat}
    (H : modObjs mods i (v :: vs) = some ks) :
    ∃ ks', modObjs mods (i + 1) vs = some ks' ∧
      ((memN i mods = false ∧ ks = ks') ∨ (∃ k, memN i mods = true ∧ v = .obj k ∧ ks = k :: ks')) := by
  simp only [modObjs] at H
  split at H
  · rename_i ks' hm hr
    exact ⟨ks', hr, Or.inl ⟨hm, (Option.some.inj H).symm⟩⟩
  · rename_i k ks' hm hr
    exact ⟨ks', hr, Or.inr ⟨k, hm, rfl, (Option.some.inj H).symm⟩⟩
  · cases H

theorem modObjs_get {mods : List Nat} : ∀ {i : Nat} {vs : List SVal} {ks : List Nat},
    modObjs mods i vs = some ks → ∀ p v, vs[p]? = some v → memN (i + p) mods = true →
    ∃ k, v = .obj k ∧ k ∈ ks
  | _, [], _, _, p, v, hp, _ => by simp at hp
  | i, u :: us, ks, H, p, v, hp, hm => by
    obtain ⟨ks', H', hc⟩ := modObjs_cons H
    cases p with
    | zero =>
      simp at hp; subst hp
      rcases hc with ⟨hf, _⟩ | ⟨k, _, rfl, rfl⟩
      · rw [Nat.add_zero, hf] at hm; cases hm
      · exact ⟨k, rfl, List.mem_cons_self ..⟩
    | succ p =>
      obtain ⟨k, rfl, hk⟩ := modObjs_get H' p v (by simpa using hp) (by rw [← hm]; congr 1; lia)
      refine ⟨k, rfl, ?_⟩
      rcases hc with ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩
      · exact hk
      · exact List.mem_cons_of_mem _ hk

theorem modObjs_mem {mods : List Nat} : ∀ {i : Nat} {vs : List SVal} {ks : List Nat},
    modObjs mods i vs = some ks → ∀ k ∈ ks, ∃ p : Nat, vs[p]? = some (SVal.obj k)
  | _, [], ks, H, k, hk => by
    simp only [modObjs, Option.some.injEq] at H; subst H; cases hk
  | i, u :: us, ks, H, k, hk => by
    obtain ⟨ks', H', hc⟩ := modObjs_cons H
    rcases hc with ⟨_, rfl⟩ | ⟨k', _, rfl, rfl⟩
    · obtain ⟨p, hp⟩ := modObjs_mem H' k hk
      exact ⟨p + 1, by simpa using hp⟩
    · rcases List.mem_cons.mp hk with rfl | hk
      · exact ⟨0, rfl⟩
      · obtain ⟨p, hp⟩ := modObjs_mem H' k hk
        exact ⟨p + 1, by simpa using hp⟩

theorem hrel_exists {objs : List SObj} {h' : Heap} (mods ks : List Nat)
    (hfr : ∀ j o, objs[j]? = some o → j ∉ ks → o.Holds h') :
    ∀ (ts : List Ty) (i : Nat) (vs : List SVal) (ws : List Value) (xs ys : Ty.Ms ts),
    Ty.ofSVals objs ts vs = some xs → SVal.Encs objs vs ws → Ty.HoldsAll h' ts ws ys →
    nonModOk mods ks i vs = true → ∃ rss, HRel mods h' ts i ws xs ys rss
  | [], _, _, _, _, _, _, _, _, _ => ⟨[], rfl⟩
  | t :: ts, i, vs, ws, (x, xs), (y, ys), H, He, Hh, Hn => by
    cases vs with
    | nil => simp only [Ty.ofSVals] at H; cases H
    | cons v vs =>
      cases He with
      | cons hv hvs =>
        rename_i w ws
        simp only [Ty.ofSVals] at H
        split at H
        · rename_i x' xs' e1 e2
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj H)
          obtain ⟨w', ws', e, hy, hys⟩ := Hh
          injection e with e1 e2
          subst e1 e2
          have hn1 := nonModOk_cons Hn
          obtain ⟨rss, hr⟩ := hrel_exists mods ks hfr ts (i + 1) vs _ xs' ys e2 hvs hys hn1.2
          cases hm : memN i mods
          · refine ⟨rss, ?_⟩
            simp only [HRel, hm]
            refine ⟨?_, hr⟩
            have hx : Ty.Holds h' t w x' := by
              refine Ty.ofSVal_holds_at t (fun j o hvj hj => hfr j o hj ?_) e1 hv
              rcases hn1.1 j hvj with h | h
              · rw [hm] at h; cases h
              · exact h
            exact Ty.Holds.unique hy hx
          · cases t
            case vecvec e =>
              obtain ⟨r, refs, rfl, hvv⟩ := hy
              exact ⟨refs :: rss, by simp only [HRel, hm, VVHead]; exact ⟨refs, rss, rfl, ⟨r, rfl, hvv⟩, hr⟩⟩
            all_goals exact ⟨rss, by simp only [HRel, hm, VVHead]; exact hr⟩
        · cases H

theorem stampOf_alloc {fresh : Bool} {t₀ b : Nat} (H : stampOf fresh t₀ = .alloc b) :
    fresh = true ∧ b = t₀ := by
  cases fresh <;> simp [stampOf] at H
  exact ⟨rfl, H.symm⟩

structure ReturnEpoch (t₀ hlen : Nat) (st : St) : Prop where
  time : t₀ < st.time
  upper : ∀ o ∈ st.objs, o.epoch ≤ t₀
  older : ∀ o ∈ st.objs, o.epoch < t₀ → ∀ r ∈ o.reach, r < hlen

theorem ReturnEpoch.push {t₀ hlen : Nat} {st : St} (hb : ReturnEpoch t₀ hlen st) {o : SObj}
    (he : o.epoch = t₀) : ReturnEpoch t₀ hlen (st.push o) := by
  refine ⟨Nat.lt_succ_of_lt hb.time, ?_, ?_⟩
  · intro p hp
    change p ∈ snoc st.objs o at hp
    rw [snoc, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hb.upper p hp
    · exact Nat.le_of_eq he
  · intro p hp hlt
    change p ∈ snoc st.objs o at hp
    rw [snoc, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact hb.older p hp hlt
    · exact (Nat.ne_of_lt hlt he).elim

theorem retPush {c : RCtx} {st : St} {env : Env} {h' : Heap} {o : SObj} (fresh : Bool) (t₀ hlen : Nat)
    (hc : c.Ok) (hR : St.Rep c st env h') (hb : ReturnEpoch t₀ hlen st) (hh₀ : c.h₀.length ≤ hlen)
    (hH : o.Holds h') (hst : o.stamp = stampOf fresh t₀) (hep : o.epoch = t₀)
    (hfr : fresh = true → hlen ≤ o.ref) : St.Rep c (st.push o) env h' := by
  refine (hR.push hc hH ?_ (hep ▸ Nat.le_of_lt hb.time) ?_ ?_ ?_).1
  · unfold SObj.StampOk
    rw [hst]
    cases fresh
    · trivial
    · exact Nat.le_trans hh₀ (hfr rfl)
  · intro b hb; rw [hst] at hb; rw [(stampOf_alloc hb).2, hep]
  · intro oj hoj b hstamp hlt hm
    rw [hst] at hstamp
    obtain ⟨hf, rfl⟩ := stampOf_alloc hstamp
    have := hb.older oj hoj hlt _ hm
    have := hfr hf
    lia
  · intro ok hok b hstamp hlt
    have he := (hR.storage.objects ok hok).2.2.2 b hstamp
    have hu := hb.upper ok hok
    lia

theorem retOut_sound {c : RCtx} {st : St} {env : Env} {h' : Heap} {Q : SVal → St → Prop}
    (name : String) (fresh : Bool) (t₀ hlen : Nat) (ret : Ty) (K : ret.M → SVal → St → Out) (hc : c.Ok)
    (hR : St.Rep c st env h') (hb : ReturnEpoch t₀ hlen st) (hh₀ : c.h₀.length ≤ hlen)
    (w : Value) (r : ret.M) (Hr : ret.Holds h' w r)
    (hfr : fresh = true → ∃ ρ, w = .ref ρ ∧ hlen ≤ ρ)
    (H : (retOut name fresh t₀ st ret K).run Q) :
    ∃ v st', st'.regs = st.regs ∧ St.Rep c st' env h' ∧ ReturnEpoch t₀ hlen st' ∧ ObjsSub st.objs st'.objs ∧
      SVal.Enc st'.objs v w ∧ (K r v st').run Q := by
  have pure : ∀ (t : Ty) (r : t.M), t.isPure = true → Ty.Holds h' t w r → SVal.Enc st.objs (Ty.sval t r) w := by
    intro t r ht hr
    obtain ⟨rfl, hok⟩ := (Ty.holds_pure ht).mp hr
    exact Ty.sval_enc _ t r hok
  have psub : ∀ o, ObjsSub st.objs (st.push o).objs := fun o k x hk hx =>
    ⟨x, by rw [show (st.push o).objs = snoc st.objs o from rfl, get_snoc_lt o (lt_of_get hk)]; exact hk,
      hx, rfl⟩
  cases ret with
  | vec e =>
    obtain ⟨ρ, rfl, hv⟩ := Hr
    have hfr' : fresh = true → hlen ≤ ρ := fun hf => by
      obtain ⟨ρ', e', hle⟩ := hfr hf; injection e' with e'; subst e'; exact hle
    refine ⟨_, st.push (.vec e ρ r (stampOf fresh t₀) t₀), rfl,
      retPush fresh t₀ hlen hc hR hb hh₀ hv rfl rfl hfr', hb.push rfl, psub _, ?_, H ρ r⟩
    rw [len]
    exact SObj.enc_of_live (o := .vec e ρ r (stampOf fresh t₀) t₀) (get_snoc_len st.objs _)
      (by intro h; cases h)
  | vecvec e =>
    obtain ⟨ρ, rs, rfl, hv⟩ := Hr
    have hfr' : fresh = true → hlen ≤ ρ := fun hf => by
      obtain ⟨ρ', e', hle⟩ := hfr hf; injection e' with e'; subst e'; exact hle
    refine ⟨_, st.push (.vecvec e ρ rs r (stampOf fresh t₀) t₀), rfl,
      retPush fresh t₀ hlen hc hR hb hh₀ hv rfl rfl hfr', hb.push rfl, psub _, ?_, H ρ rs r⟩
    rw [len]
    exact SObj.enc_of_live (o := .vecvec e ρ rs r (stampOf fresh t₀) t₀) (get_snoc_len st.objs _)
      (by intro h; cases h)
  | mstruct g fs =>
    obtain ⟨ρ, rfl, hw, hok⟩ := Hr
    have hfr' : fresh = true → hlen ≤ ρ := fun hf => by
      obtain ⟨ρ', e', hle⟩ := hfr hf; injection e' with e'; subst e'; exact hle
    have hv : (SObj.cell g ρ (Ty.svals fs r) (stampOf fresh t₀) t₀).Holds h' :=
      ⟨Ty.encs fs r, hw, Ty.svals_encs [] fs r hok⟩
    refine ⟨_, st.push (.cell g ρ (Ty.svals fs r) (stampOf fresh t₀) t₀), rfl,
      retPush fresh t₀ hlen hc hR hb hh₀ hv rfl rfl hfr', hb.push rfl, psub _, ?_, H ρ r⟩
    rw [len]
    exact SObj.enc_of_live (o := .cell g ρ (Ty.svals fs r) (stampOf fresh t₀) t₀) (get_snoc_len st.objs _)
      (by intro h; cases h)
  | nothing =>
    obtain ⟨rfl, -⟩ := Hr
    exact ⟨_, st, rfl, hR, hb, ObjsSub.refl _, .nothing, H⟩
  | sym g =>
    obtain ⟨rfl, -⟩ := Hr
    exact ⟨_, st, rfl, hR, hb, ObjsSub.refl _, .sym, H⟩
  | _ => exact ⟨_, st, rfl, hR, hb, ObjsSub.refl _, pure _ r rfl Hr, H r⟩

mutual
theorem returnShape_sound {c : RCtx} {env : Env} {h : Heap} {Q : SVal → St → Prop}
    (fresh : Bool) (t₀ hlen : Nat) (hc : c.Ok) (hh : c.h₀.length ≤ hlen) :
    ∀ {t} (shape : ReturnShape t) (st : St) (K : t.M → SVal → St → Out),
      St.Rep c st env h → ReturnEpoch t₀ hlen st → ∀ w r, shape.Holds h w r →
      (fresh = true → shape.Fresh hlen w) → (shape.out fresh t₀ st K).run Q →
      ∃ v st', st'.regs = st.regs ∧ St.Rep c st' env h ∧ ReturnEpoch t₀ hlen st' ∧
        ObjsSub st.objs st'.objs ∧ SVal.Enc st'.objs v w ∧ (K r v st').run Q
  | _, .atom t track name, st, K, hr, hb, w, r, hx, hf, H =>
    retOut_sound name (fresh && track) t₀ hlen t K hc hr hb hh w r hx (by
      intro ht
      obtain ⟨hfr, rfl⟩ := Bool.and_eq_true_iff.mp ht
      exact hf hfr) H
  | _, .tuple fields, st, K, hr, hb, w, xs, hx, hf, H => by
    obtain ⟨ws, rfl, hs⟩ := hx
    obtain ⟨vs, st', he, hr', hb', hsub, hvs, HK⟩ :=
      returnFields_sound fresh t₀ hlen hc hh fields st _ hr hb ws xs hs (fun h => hf h ws rfl) H
    exact ⟨.tuple vs, st', he, hr', hb', hsub, .tuple hvs, HK⟩

theorem returnFields_sound {c : RCtx} {env : Env} {h : Heap} {Q : SVal → St → Prop}
    (fresh : Bool) (t₀ hlen : Nat) (hc : c.Ok) (hh : c.h₀.length ≤ hlen) :
    ∀ {ts} (fields : ReturnFields ts) (st : St) (K : Ty.Ms ts → List SVal → St → Out),
      St.Rep c st env h → ReturnEpoch t₀ hlen st → ∀ ws xs, fields.Holds h ws xs →
      (fresh = true → fields.Fresh hlen ws) → (fields.out fresh t₀ st K).run Q →
      ∃ vs st', st'.regs = st.regs ∧ St.Rep c st' env h ∧ ReturnEpoch t₀ hlen st' ∧
        ObjsSub st.objs st'.objs ∧ SVal.Encs st'.objs vs ws ∧ (K xs vs st').run Q
  | _, .nil, st, _, hr, hb, _, (), hx, _, H => by
    subst hx
    exact ⟨[], st, rfl, hr, hb, ObjsSub.refl _, .nil, H⟩
  | _, .cons head tail, st, _, hr, hb, ws, (x, xs), hx, hf, H => by
    obtain ⟨w, rest, rfl, hw, hrest⟩ := hx
    obtain ⟨v, st', he, hr', hb', hsub, hv, H'⟩ :=
      returnShape_sound fresh t₀ hlen hc hh head st _ hr hb w x hw (fun h => (hf h).1) H
    obtain ⟨vs, st'', he', hr'', hb'', hsub', hvs, HK⟩ :=
      returnFields_sound fresh t₀ hlen hc hh tail st' _ hr' hb' rest xs hrest (fun h => (hf h).2) H'
    exact ⟨v :: vs, st'', he'.trans he, hr'', hb'', hsub.trans hsub', .cons (hv.mono hsub') hvs, HK⟩
end

end Vjl.Logic
