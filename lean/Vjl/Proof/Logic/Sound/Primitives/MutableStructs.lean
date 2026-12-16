/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.VectorAllocation

namespace Vjl.Logic

theorem band_true' {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [band]

mutual
theorem SVal.Enc.toNil {objs : List SObj} : ∀ {v : SVal} {w : Value}, SVal.Enc objs v w →
    SVal.pureB v = true → SVal.Enc [] v w
  | _, _, .int h, _ => .int h
  | _, _, .big, _ => .big
  | _, _, .lit, _ => .lit
  | _, _, .prop h, _ => .prop h
  | _, _, .nothing, _ => .nothing
  | _, _, .sym, _ => .sym
  | _, _, .tuple h, hp => .tuple (SVal.Encs.toNil h (by simpa [SVal.pureB] using hp))
  | _, _, .struct h, hp => .struct (SVal.Encs.toNil h (by simpa [SVal.pureB] using hp))
  | _, _, .raw, _ => .raw
  | _, _, .val h1, _ => .val h1
  | _, _, .obj _ _, hp => by simp [SVal.pureB] at hp

theorem SVal.Encs.toNil {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value}, SVal.Encs objs vs ws →
    SVal.puresB vs = true → SVal.Encs [] vs ws
  | _, _, .nil, _ => .nil
  | _, _, .cons h hs, hp => by
    have := band_true' (by simpa [SVal.puresB] using hp)
    exact .cons (SVal.Enc.toNil h this.1) (SVal.Encs.toNil hs this.2)
end

theorem ObjsSub.nil (objs : List SObj) : ObjsSub [] objs := fun _ _ hk => by simp at hk

theorem SVal.Enc.ofNil {objs : List SObj} {v : SVal} {w : Value} (H : SVal.Enc [] v w) : SVal.Enc objs v w :=
  H.mono (ObjsSub.nil objs)

theorem SVal.Encs.length {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value},
    SVal.Encs objs vs ws → vs.length = ws.length
  | _, _, .nil => rfl
  | _, _, .cons _ hs => by simp [SVal.Encs.length hs]

theorem SVal.Encs.set {objs : List SObj} {v : SVal} {w : Value} (hv : SVal.Enc objs v w) :
    ∀ {vs : List SVal} {ws : List Value} (i : Nat), SVal.Encs objs vs ws →
      SVal.Encs objs (vs.set i v) (ws.set i w)
  | _, _, _, .nil => .nil
  | _, _, 0, .cons _ hs => .cons hv hs
  | _, _, i + 1, .cons h hs => .cons h (SVal.Encs.set hv i hs)

theorem aliasOutC_run (ok : SObj) (k : Nat) : ∀ (j : Nat) (l : List SObj) (o : Out) (K : SVal → St → Prop),
    (aliasOutC ok k j l o).run K →
    (∀ i oj, l[i]? = some oj → j + i ≠ k → distinct oj ok = true ∨ isCell oj = false ∨ oj.apartS ok) ∧
      o.run K
  | _, [], _, _, H => ⟨fun i oj h => by simp at h, H⟩
  | j, oj :: rest, o, K, H => by
    have step : ∀ (H' : (aliasOutC ok k (j + 1) rest o).run K)
        (hj : j ≠ k → distinct oj ok = true ∨ isCell oj = false ∨ oj.apartS ok),
        (∀ i oj', (oj :: rest)[i]? = some oj' → j + i ≠ k →
          distinct oj' ok = true ∨ isCell oj' = false ∨ oj'.apartS ok) ∧ o.run K := by
      intro H' hj
      obtain ⟨A, B⟩ := aliasOutC_run ok k (j + 1) rest o K H'
      refine ⟨fun i oj' hi hne => ?_, B⟩
      cases i with
      | zero => simp at hi; subst hi; exact hj hne
      | succ i => exact A i oj' (by simpa using hi) (by lia)
    cases hb : Nat.beq j k <;> cases hd : distinct oj ok <;> cases hv : isCell oj <;>
      simp only [aliasOutC, hb, hd, hv, bor, bnot] at H
    · exact step H fun _ => Or.inr (Or.inl hv)
    · exact step H.2 fun _ => Or.inr (Or.inr H.1)
    · exact step H fun _ => Or.inl hd
    · exact step H fun _ => Or.inl hd
    · exact step H fun hne => absurd (Nat.eq_of_beq_eq_true hb) hne
    · exact step H fun hne => absurd (Nat.eq_of_beq_eq_true hb) hne
    · exact step H fun _ => Or.inl hd
    · exact step H fun _ => Or.inl hd

variable {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop} {vs : List SVal}
  {ws : List Value}

theorem symNewMut_sound (tag : Nat) (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symNewMut tag vs st).run K) :
    SymOk c st env K (Prim.newMut tag ws h) := by
  unfold symNewMut at H
  split at H
  · rename_i hp
    obtain ⟨hR', -⟩ := hR.alloc (o := .cell tag h.length vs (.alloc st.time) st.time) hc (.mut tag ws)
      rfl rfl rfl ⟨ws, by simp, SVal.Encs.toNil hvs hp⟩
    refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
    rw [len]
    exact SObj.enc_of_live (o := .cell tag h.length vs (.alloc st.time) st.time)
      (get_snoc_len st.objs _) (by intro h; cases h)
  · exact H.elim

theorem SVal.Encs.append {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value} {us : List SVal}
    {xs : List Value}, SVal.Encs objs vs ws → SVal.Encs objs us xs → SVal.Encs objs (vs ++ us) (ws ++ xs)
  | _, _, _, _, .nil, h => h
  | _, _, _, _, .cons hv hs, h => .cons hv (SVal.Encs.append hs h)

theorem _root_.Vjl.Junk.omitted_sound (a : Nat) : ∀ (ks : List (Option Junk)) (j : Nat),
    Junk.omittedTotal ks = true → ∃ (xs : Ty.Ms (Junk.omittedTys ks)) (us : List Value),
      Junk.omitted a j ks = some us ∧ Ty.oks (Junk.omittedTys ks) xs ∧
      SVal.Encs [] (Junk.omittedSVals ks xs) us
  | [], _, _ => ⟨(), [], rfl, trivial, .nil⟩
  | none :: ks, j, hk => by
    obtain ⟨xs, us, hus, hoks, he⟩ := Junk.omitted_sound a ks (j + 1) hk
    exact ⟨xs, Value.undef :: us, by simp only [Junk.omitted, hus, Option.map_some], hoks, .cons .sym he⟩
  | some k :: ks, j, hk => by
    obtain ⟨h1, h2⟩ := band_eq_true hk
    obtain ⟨x, hx, hok⟩ := k.value_sound h1 (junk a j)
    obtain ⟨xs, us, hus, hoks, he⟩ := Junk.omitted_sound a ks (j + 1) h2
    exact ⟨(x, xs), Ty.enc k.ty x :: us, by simp only [Junk.omitted, hx, hus], ⟨hok, hoks⟩,
      .cons (Ty.sval_enc [] k.ty x hok) he⟩

theorem symNewMutJunk_sound (tag : Nat) (omitted : List (Option Junk)) (hc : c.Ok)
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symNewMutJunk tag omitted vs st).run K) :
    SymOk c st env K (Prim.newMutJunk tag omitted ws h) := by
  unfold symNewMutJunk at H
  split at H
  · rename_i hp ht
    obtain ⟨xs, us, hus, hoks, he⟩ := Junk.omitted_sound h.length omitted ws.length ht
    have H := H xs hoks
    obtain ⟨hR', -⟩ := hR.alloc
      (o := .cell tag h.length (vs ++ Junk.omittedSVals omitted xs) (.alloc st.time) st.time) hc
      (.mut tag (ws ++ us)) rfl rfl rfl ⟨ws ++ us, by simp, SVal.Encs.append (SVal.Encs.toNil hvs hp) he⟩
    refine ⟨.ref h.length, _, by simp only [Prim.newMutJunk, hus, Option.map_some], _, st.push _, rfl, hR', ?_,
      H h.length⟩
    rw [len]
    exact SObj.enc_of_live (o := .cell tag h.length (vs ++ Junk.omittedSVals omitted xs) (.alloc st.time) st.time)
      (get_snoc_len st.objs _) (by intro h; cases h)
  · exact H.elim

theorem symNewMutT_sound (tag : Nat) (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symNewMutT tag vs st).run K) :
    SymOk c st env K (Prim.newMutOfTuple tag ws h) := by
  unfold symNewMutT at H
  split at H
  · rename_i us
    obtain ⟨w, rfl, hw⟩ := Encs.one hvs
    obtain ⟨ws', rfl, hws⟩ := Enc.tuple_inv hw
    exact symNewMut_sound tag hc hR hws H
  · exact H.elim

theorem cellField_inv (hR : St.Rep c st env h) {i : Nat} {v : SVal} (H : cellField st i vs = some v)
    (hvs : SVal.Encs st.objs vs ws) :
    ∃ k tag r fs s n ws', vs = [.obj k] ∧ ws = [.ref r] ∧ st.objs[k]? = some (.cell tag r fs s n) ∧
      h[r]? = some (.mut tag ws') ∧ SVal.Encs [] fs ws' ∧ ∃ w, ws'[i - 1]? = some w ∧ SVal.Enc [] v w := by
  unfold cellField at H
  split at H
  · rename_i k
    obtain ⟨w0, rfl, h0⟩ := Encs.one hvs
    obtain ⟨hk, -, rfl, hH⟩ := obj_inv hR h0
    revert H hk hH
    cases st.obj k with
    | cell tag r fs s n =>
      intro H hk hH
      obtain ⟨ws', hw, he⟩ := hH
      dsimp only at H
      rw [get?] at H
      obtain ⟨w, hw', hv⟩ := Encs.get he H
      exact ⟨k, tag, r, fs, s, n, ws', rfl, rfl, hk, hw, he, w, hw', hv⟩
    | _ => intro H; cases H
  · cases H

theorem undef_false {v : SVal} {w : Value} (hv : SVal.Enc [] v w) (hu : SVal.undef? v = some false) :
    w ≠ .sym 0 := by
  cases hv with
  | sym =>
    intro e
    cases e
    revert hu
    decide
  | raw => simp [SVal.undef?] at hu
  | @val t x _ =>
    exact Ty.enc_solid t x (by simpa [SVal.undef?] using hu)
  | _ => intro e; cases e

theorem undef_true {v : SVal} {w : Value} (hv : SVal.Enc [] v w) (hu : SVal.undef? v = some true) :
    w = .sym 0 := by
  cases hv <;> simp [SVal.undef?] at hu
  all_goals simp_all

theorem getMut_some {h : Heap} {r tag i : Nat} {ws' : List Value} {w : Value}
    (hr : h[r]? = some (.mut tag ws')) (hw : ws'[i - 1]? = some w) (hne : w ≠ .sym 0) :
    Prim.getMut i [.ref r] h = some (w, h) := by
  simp only [Prim.getMut, hr, hw]
  first
  | done
  | cases w with
    | sym g =>
      cases g with
      | zero => exact absurd rfl hne
      | succ g => rfl
    | _ => rfl

theorem isAssigned_some {h : Heap} {r tag i : Nat} {ws' : List Value} {w : Value} {b : Bool}
    (hr : h[r]? = some (.mut tag ws')) (hw : ws'[i - 1]? = some w)
    (hb : (b = true → w = .sym 0) ∧ (b = false → w ≠ .sym 0)) :
    Prim.isAssigned i [.ref r] h = some (.bool (bnot b), h) := by
  simp only [Prim.isAssigned, hr, hw]
  cases b with
  | true => rw [hb.1 rfl]; rfl
  | false =>
    have hne := hb.2 rfl
    cases w with
    | sym g =>
      cases g with
      | zero => exact absurd rfl hne
      | succ g => rfl
    | _ => rfl

theorem symGetMut_sound (i : Nat) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symGetMut i vs st).run K) : SymOk c st env K (Prim.getMut i ws h) := by
  unfold symGetMut at H
  split at H
  · rename_i v hf
    obtain ⟨k, tag, r, fs, s, n, ws', rfl, rfl, hk, hr, he, w, hw, hv⟩ := cellField_inv hR hf hvs
    split at H
    · rename_i hu
      rw [getMut_some hr hw (undef_false hv hu)]
      exact SymOk.pure hR hv.ofNil H
    · exact H.elim
  · exact H.elim

theorem symIsAssigned_sound (i : Nat) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symIsAssigned i vs st).run K) : SymOk c st env K (Prim.isAssigned i ws h) := by
  unfold symIsAssigned at H
  split at H
  · rename_i v hf
    obtain ⟨k, tag, r, fs, s, n, ws', rfl, rfl, hk, hr, he, w, hw, hv⟩ := cellField_inv hR hf hvs
    split at H
    · rename_i b hu
      have hb : (b = true → w = .sym 0) ∧ (b = false → w ≠ .sym 0) :=
        ⟨fun e => undef_true hv (e ▸ hu), fun e => undef_false hv (e ▸ hu)⟩
      rw [isAssigned_some hr hw hb]
      exact SymOk.pure hR .lit H
    · exact H.elim
  · exact H.elim

theorem symSetMut_sound (i : Nat) (hc : c.Ok) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symSetMut i vs st).run K) : SymOk c st env K (Prim.setMut i ws h) := by
  unfold symSetMut at H
  split at H
  · rename_i k v
    obtain ⟨wa, wv, rfl, ha, hv⟩ := Encs.two hvs
    obtain ⟨hk, hne, rfl, hH⟩ := obj_inv hR ha
    revert H hne hH hk
    cases st.obj k with
    | cell tag r fs s n =>
      intro H hk _ hH
      unfold symSetCell at H
      cases hp : SVal.pureB v <;> cases hlt : Nat.blt (i - 1) (len fs) <;> simp only [hp, hlt] at H
      all_goals try exact (Out.run_stuck H).elim
      · obtain ⟨hal, hK⟩ := aliasOutC_run _ k 0 st.objs _ K H
        have eok : st.obj k = .cell tag r fs s n := getD_of_get hk
        obtain ⟨ws', hr, he⟩ := hH
        have hlt' : i - 1 < ws'.length := by
          rw [← SVal.Encs.length he, ← len]; exact Nat.blt_eq.mp hlt
        show SymOk c st env K (Prim.setMut i [.ref r, wv] h)
        simp only [Prim.setMut, hr, ite_eq_left hlt']
        have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := by
          intro j oj hjk hj
          rcases hal j oj hj (by lia) with hd | hcl | ha'
          · exact apart_of_alias hR hj hk (by intro h; cases h) (Or.inl (eok ▸ hd))
          · intro hm
            obtain ⟨es, element, hes⟩ := SObj.reach_vec (hR.objs_holds _ (List.mem_of_getElem? hj)) hcl r hm
            rw [hr] at hes; cases hes
          · exact apart_of_alias hR hj hk (by intro h; cases h) (Or.inr (eok ▸ ha'))
        have hH' : (SObj.cell tag r (setAt fs (i - 1) v) s n).Holds (h.set r (.mut tag (ws'.set (i - 1) wv))) :=
          ⟨ws'.set (i - 1) wv, by simp [List.getElem?_set_self (lt_of_get hr)],
            by rw [setAt]; exact SVal.Encs.set (SVal.Enc.toNil hv hp) _ he⟩
        obtain ⟨hR', hsub⟩ := hR.write (o' := .cell tag r (setAt fs (i - 1) v) s n) hc hk
          ⟨rfl, rfl, rfl, rfl⟩ (by intro h; cases h) hH' (Frame.set_self h r _) hap
        exact ⟨_, _, rfl, v, st.write k _, rfl, hR', hv.mono hsub, hK⟩
    | _ => intro H; unfold symSetCell at H; exact (Out.run_stuck H).elim
  · exact H.elim

theorem IntTy.beq_eq (a b : IntTy) : (a == b) = IntTy.beqL a b := by
  cases a <;> cases b <;> rfl

theorem isaS_sound (hR : St.Rep c st env h) {t : TypeTest} {v : SVal} {w : Value} {b : Bool}
    (He : SVal.Enc st.objs v w) (H : isaS st t v = some b) : t.holds w h = b := by
  cases He with
  | obj hk hl =>
    rename_i k o
    have ho : st.obj k = o := getD_of_get hk
    have hH := hR.objs_holds o (List.mem_of_getElem? hk)
    cases t <;> simp only [isaS] at H <;> (try simp only [Option.some.injEq] at H) <;>
      (try subst H) <;> (try rfl)
    · rename_i g
      rw [ho]
      simp only [TypeTest.holds]
      cases o with
      | none => rcases hl with h | ⟨_, _, _, _, _, _, h⟩ <;> cases h
      | vec e r xs s n => simp only [SObj.ref, hH.1, mutTag]
      | vecvec e r refs xss s n => simp only [SObj.ref, hH.1, mutTag]
      | cell tag r fs s n =>
        obtain ⟨ws', hr, _⟩ := hH
        simp only [SObj.ref, hr, mutTag, nat_beq_eq]
    · rename_i g
      rw [ho] at H
      simp only [TypeTest.holds]
      cases o with
      | none => rcases hl with h | ⟨_, _, _, _, _, _, h⟩ <;> cases h
      | vec e r xs s n =>
        simp only [vecTy, Option.some.injEq] at H
        simp only [SObj.ref, hH.1, H]
      | vecvec e r refs xss s n =>
        simp only [vecTy, Option.some.injEq] at H
        simp only [SObj.ref, hH.1, H]
      | cell tag r fs s n =>
        simp only [vecTy, Option.some.injEq] at H
        obtain ⟨ws', hr, _⟩ := hH
        simp only [SObj.ref, hr, H]
  | tuple hs =>
    cases t <;> simp only [isaS, Option.some.injEq] at H <;> subst H <;> try rfl
    simp only [TypeTest.holds, len, SVal.Encs.length hs, nat_beq_eq]
  | struct hs =>
    cases t <;> simp only [isaS, Option.some.injEq] at H <;> subst H <;> try rfl
    all_goals simp only [TypeTest.holds, nat_beq_eq]
  | int hr =>
    cases t <;> simp only [isaS, Option.some.injEq] at H <;> subst H <;> try rfl
    simp only [TypeTest.holds, IntTy.beq_eq]
  | sym =>
    cases t <;> simp only [isaS, Option.some.injEq] at H <;> subst H <;> try rfl
    all_goals simp only [TypeTest.holds, nat_beq_eq]
  | raw =>
    cases t <;> cases w <;> first
      | (simp [isaS] at H; done)
      | (simp only [isaS, Option.some.injEq] at H; subst H; rfl)
  | val =>
    rename_i s x _
    cases t <;> cases s <;> first
      | (simp [isaS] at H; done)
      | (simp only [isaS, Option.some.injEq] at H; subst H; rfl)
  | _ => cases t <;> simp only [isaS, Option.some.injEq] at H <;> subst H <;> rfl

theorem symIsa_sound (t : TypeTest) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symIsa t vs st).run K) : SymOk c st env K (Prim.isa t ws h) := by
  unfold symIsa at H
  split at H
  · rename_i v
    split at H
    · rename_i b hb
      obtain ⟨w, rfl, hw⟩ := Encs.one hvs
      simp only [Prim.isa, isaS_sound hR hw hb]
      exact SymOk.pure hR .lit H
    · exact H.elim
  · exact H.elim

theorem symAssert_sound (t : TypeTest) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symAssert t vs st).run K) : SymOk c st env K (Prim.assertType t ws h) := by
  unfold symAssert at H
  split at H
  · rename_i v
    split at H
    · rename_i hb
      obtain ⟨w, rfl, hw⟩ := Encs.one hvs
      simp only [Prim.assertType, isaS_sound hR hw hb, ite_true]
      exact SymOk.pure hR hw H
    · exact H.elim
  · exact H.elim

end Vjl.Logic
