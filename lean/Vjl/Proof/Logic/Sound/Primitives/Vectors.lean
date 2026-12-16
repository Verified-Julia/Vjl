/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.Values

namespace Vjl.Logic

variable {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop} {vs : List SVal}
  {ws : List Value}

theorem nat_beq_eq (a b : Nat) : Nat.beq a b = (a == b) := by
  cases hb : Nat.beq a b
  · have hne : a ≠ b := fun e => by subst e; rw [Nat.beq_refl] at hb; cases hb
    simp [hne]
  · simp [Nat.eq_of_beq_eq_true hb]

theorem egalS_sound {st : St} {h : Heap} {a b v : SVal} {wa wb : Value}
    (holds : ∀ o ∈ st.objs, o.Holds h) (H : egalS st a b = some v)
    (ha : SVal.Enc st.objs a wa) (hb : SVal.Enc st.objs b wb) :
    ∃ r, Value.egal? wa wb = some r ∧ SVal.Enc st.objs v (.bool r) := by
  cases a <;> cases b <;> simp only [egalS] at H <;> try (cases H; done)
  all_goals obtain rfl := Option.some.inj H
  all_goals cases ha <;> cases hb
  all_goals first | exact ⟨false, rfl, .lit⟩ | exact ⟨true, rfl, .lit⟩ | skip
  · rename_i s a t b _ _
    refine ⟨_, rfl, ?_⟩
    cases hst : IntTy.beqL s t
    · have hne : s ≠ t := fun e => by subst e; rw [IntTy.beqL_refl] at hst; cases hst
      have e : (s == t) = false := by simp [hne]
      rw [e, Bool.false_and]
      exact .lit
    · cases IntTy.eq_of_beqL hst
      refine .prop ?_
      simp
  · refine ⟨_, rfl, ?_⟩
    rename_i a b
    cases a <;> cases b <;> exact .lit
  · refine ⟨_, rfl, ?_⟩
    rw [nat_beq_eq]
    exact .lit
  · rename_i oj _ hj ok _ hk
    refine ⟨_, rfl, ?_⟩
    unfold St.obj
    rw [getD_of_get hj, getD_of_get hk]
    split
    · rename_i hd
      have ne := differentHeads_sound (holds _ (List.mem_of_getElem? hj)) (holds _ (List.mem_of_getElem? hk)) hd
      simp only [beq_eq_false_iff_ne.mpr ne]
      exact .lit
    · exact .prop (by simp)

theorem symEgal_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symEgal vs st).run K) : SymOk c st env K (Prim.egal ws h) := by
  unfold symEgal at H
  split at H
  · split at H
    · rename_i a b v e
      obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
      obtain ⟨r, er, hr⟩ := egalS_sound hR.objs_holds e ha hb
      simp only [Prim.egal, er]
      exact SymOk.pure hR hr H
    · exact H.elim
  · exact H.elim

theorem obj_inv {c : RCtx} {st : St} {env : Env} {h : Heap} (hR : St.Rep c st env h) {k : Nat}
    {w : Value} (He : SVal.Enc st.objs (.obj k) w) :
    st.objs[k]? = some (st.obj k) ∧ st.obj k ≠ .none ∧ w = .ref (st.obj k).ref ∧ (st.obj k).Holds h := by
  obtain ⟨o, hk, hne, rfl⟩ := SObj.enc_live He
  have e : st.obj k = o := getD_of_get hk
  rw [e]
  exact ⟨hk, hne, rfl, hR.objs_holds o (List.mem_of_getElem? hk)⟩

theorem symGuardIndex_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symGuardIndex vs st).run K) : SymOk c st env K (Prim.guardIndex ws h) := by
  have main (k : Nat) (valid : Nat → Prop) :
      (symVecLen (fun n => .prop .bounds (valid n)) [.obj k] st).run K → st.obj k ≠ .none → (st.obj k).Holds h →
      ∃ es element, h[(st.obj k).ref]? = some (.vec es element) ∧ K (.prop .bounds (valid es.length)) st := by
    intro H hne hH
    simp only [symVecLen] at H
    revert H hne hH
    cases st.obj k with
    | none => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H _ hH
      exact ⟨_, _, hH.1, by rw [List.length_map]; exact H⟩
    | vecvec e r refs xss s n =>
      intro H _ hH
      exact ⟨_, _, hH.1, by rw [List.length_map, hH.2.1]; exact H⟩
  unfold symGuardIndex at H
  split at H
  · rename_i k s i
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨-, hne, rfl, hH⟩ := obj_inv hR ha
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    obtain ⟨es, element, hes, hK⟩ := main k (fun n => 1 ≤ i ∧ i ≤ (n : Int)) H hne hH
    simp only [Prim.guardIndex, hes]
    exact SymOk.pure hR Enc.bool_of hK
  · rename_i k u s i
    obtain ⟨wa, wu, wb, rfl, ha, -, hb⟩ := Encs.three hvs
    obtain ⟨-, hne, rfl, hH⟩ := obj_inv hR ha
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    obtain ⟨es, element, hes, hK⟩ := main k (fun n => 1 ≤ i ∧ i ≤ (n : Int)) H hne hH
    simp only [Prim.guardIndex, hes]
    exact SymOk.pure hR Enc.bool_of hK
  · rename_i k tag u a u' b
    obtain ⟨wv, wr, rfl, hv, hr⟩ := Encs.two hvs
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Enc.pair_int_inv hr
    obtain ⟨rfl, _⟩ := Enc.int_inv ha
    obtain ⟨rfl, _⟩ := Enc.int_inv hb
    obtain ⟨_, hne, rfl, hh⟩ := obj_inv hR hv
    obtain ⟨es, element, hes, hK⟩ := main k (Prim.sliceInBounds a b) H hne hh
    simp only [Prim.guardIndex, hes]
    exact SymOk.pure hR Enc.bool_of hK
  · exact H.elim

theorem symVecLen_sound (f : Nat → SVal) (g : Nat → Value) (P : Prim)
    (hP : ∀ r es element h, h[r]? = some (.vec es element) → P [.ref r] h = some (g es.length, h))
    (hfg : ∀ n : Nat, IntTy.i64.InRange n → SVal.Enc st.objs (f n) (g n))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symVecLen f vs st).run K) :
    SymOk c st env K (P ws h) := by
  unfold symVecLen at H
  split at H
  · rename_i k
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨-, hne, rfl, hH⟩ := obj_inv hR ha
    revert H hne hH
    cases st.obj k with
    | none => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H _ hH
      show SymOk c st env K (P [Value.ref r] h)
      rw [hP _ _ _ _ hH.1]
      simp only [List.length_map]
      exact SymOk.pure hR (hfg _ hH.2.2) H
    | vecvec e r refs xss s n =>
      intro H _ hH
      show SymOk c st env K (P [Value.ref r] h)
      rw [hP _ _ _ _ hH.1]
      simp only [List.length_map, hH.2.1]
      exact SymOk.pure hR (hfg _ hH.2.2.1) H
  · exact H.elim

end Vjl.Logic
