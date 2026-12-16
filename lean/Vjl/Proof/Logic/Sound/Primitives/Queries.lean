/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.VectorAllocation
import Vjl.Proof.Logic.Sound.Primitives.Float64

namespace Vjl.Logic

variable {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop} {vs : List SVal}
  {ws : List Value}

theorem beqB_eq (a b : Bool) : beqB a b = (a == b) := by cases a <;> cases b <;> rfl

theorem symBoolEq_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symBoolEq vs st).run K) : SymOk c st env K (Prim.boolEq ws h) := by
  unfold symBoolEq at H
  split at H
  · rename_i a b
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    rw [Enc.lit_inv ha, Enc.lit_inv hb]
    refine SymOk.pure hR ?_ H
    rw [beqB_eq]
    exact .lit
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨a, rfl, pa⟩ := Enc.prop_inv ha
    obtain ⟨b, rfl, pb⟩ := Enc.prop_inv hb
    refine SymOk.pure hR (.prop ?_) H
    rw [← pa, ← pb]
    cases a <;> cases b <;> simp
  · rename_i a _ _
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    rw [Enc.lit_inv ha]
    obtain ⟨b, rfl, pb⟩ := Enc.prop_inv hb
    refine SymOk.pure hR (.prop ?_) H
    rw [← pb]
    cases a <;> cases b <;> simp
  · rename_i _ _ b
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨a, rfl, pa⟩ := Enc.prop_inv ha
    rw [Enc.lit_inv hb]
    refine SymOk.pure hR (.prop ?_) H
    rw [← pa]
    cases a <;> cases b <;> simp
  · exact H.elim

theorem symBigShift_sound (op : Int → Nat → Int) (P : Prim)
    (hP : ∀ s a n h, 0 ≤ n → P [.big a, .int s n] h = some (.big (op a n.toNat), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symBigShift op vs st).run K) :
    SymOk c st env K (P ws h) := by
  unfold symBigShift at H
  split at H
  · obtain ⟨wa, wn, rfl, ha, hn⟩ := Encs.two hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv hn
    rw [Enc.big_inv ha, hP _ _ _ _ H.1]
    exact SymOk.pure hR .big H.2
  · exact H.elim

theorem symRangeLength_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symRangeLength vs st).run K) : SymOk c st env K (Prim.rangeLength ws h) := by
  unfold symRangeLength at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨wx, wy, rfl, hx, hy⟩ := Enc.pair_int_inv ha
    obtain ⟨rfl, -⟩ := Enc.int_inv hx
    obtain ⟨rfl, -⟩ := Enc.int_inv hy
    obtain ⟨hin, hK⟩ := H
    simp only [Prim.rangeLength, IntTy.wrap_eq_self hin]
    exact SymOk.pure hR (.int hin) hK
  · exact H.elim

theorem SVal.str?_enc {objs : List SObj} {v : SVal} {w : Value} {a : Str} (H : SVal.str? v = some a)
    (hv : SVal.Enc objs v w) : w = .str a := by
  cases v <;> try (cases H; done)
  rename_i x
  cases x <;> try (cases H; done)
  cases H
  exact Enc.raw_inv hv

theorem strParts_sound {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value} {s : Str},
    SVal.Encs objs vs ws → strParts vs = some s → Prim.strConcat.go ws = some s
  | [], _, _, .nil, H => by cases H; rfl
  | v :: vs, _ :: _, s, .cons hv hvs, H => by
    simp only [strParts] at H
    split at H
    · rename_i a rest ha hrest
      cases H
      rw [SVal.str?_enc ha hv]
      simp only [Prim.strConcat.go, strParts_sound hvs hrest, Option.map_some]
    · cases H

theorem symStrConcat_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symStrConcat vs st).run K) : SymOk c st env K (Prim.strConcat ws h) := by
  unfold symStrConcat at H
  split at H
  · rename_i s hs
    have e : Prim.strConcat ws h = some (.str s, h) := by
      simp only [Prim.strConcat, strParts_sound hvs hs, Option.map_some]
    rw [e]
    exact SymOk.pure hR .raw H
  · exact H.elim

theorem symStrLength_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symStrLength vs st).run K) : SymOk c st env K (Prim.strLength ws h) := by
  unfold symStrLength at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    rw [Enc.raw_inv ha]
    exact SymOk.pure hR (.int H.1) H.2
  · exact H.elim

theorem vecFirst_eq (r : Nat) (h : Heap) (t : IntTy) :
    Prim.vecFirst [.ref r] h = Prim.vecGet [.ref r, .int t 1] h := by
  simp only [Prim.vecFirst, Prim.vecGet]
  split
  · rename_i es _ _
    cases es with
    | nil => simp [vget, assigned]
    | cons a tail =>
      simp only [vget, List.head?_cons, List.length_cons]
      rw [ite_eq_left ⟨Int.le_refl _, by lia⟩]
      rfl
  · rfl

theorem vecLast_eq {r : Nat} {h : Heap} {es : List Value} {element : Ty}
    (hr : h[r]? = some (.vec es element)) (t : IntTy) :
    Prim.vecLast [.ref r] h = Prim.vecGet [.ref r, .int t es.length] h := by
  simp only [Prim.vecLast, Prim.vecGet, hr]
  congr 1
  by_cases hne : es = []
  · subst hne
    simp [vget, assigned]
  · have hl : 0 < es.length := List.length_pos_iff.2 hne
    rw [vget, ite_eq_left ⟨by lia, Int.le_refl _⟩, List.getLast?_eq_getElem?,
      show ((es.length : Int) - 1).toNat = es.length - 1 by lia]

theorem symVecFirst_sound (hc : c.Ok) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecFirst vs st).run K) : SymOk c st env K (Prim.vecFirst ws h) := by
  unfold symVecFirst at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨-, -, rfl, -⟩ := obj_inv hR ha
    rw [vecFirst_eq _ _ .i64]
    exact symVecGet_sound hc hR (.cons ha (.cons (.int (by decide)) .nil)) H
  · exact H.elim

theorem symVecLast_sound (hc : c.Ok) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecLast vs st).run K) : SymOk c st env K (Prim.vecLast ws h) := by
  unfold symVecLast at H
  split at H
  · rename_i k
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨-, -, rfl, hH⟩ := obj_inv hR ha
    revert H hH ha
    cases st.obj k with
    | none => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H hH ha
      show SymOk c st env K (Prim.vecLast [.ref r] h)
      rw [vecLast_eq hH.1 .i64, List.length_map]
      exact symVecGet_sound hc hR (.cons ha (.cons (.int hH.2.2) .nil)) H
    | vecvec e r refs xss s n =>
      intro H hH ha
      show SymOk c st env K (Prim.vecLast [.ref r] h)
      rw [vecLast_eq hH.1 .i64, List.length_map, hH.2.1]
      exact symVecGet_sound hc hR (.cons ha (.cons (.int hH.2.2.1) .nil)) H
  · exact H.elim

theorem assigned_some {v : Value} (hv : v ≠ .sym 0) : assigned (some v) = some v := by
  unfold assigned
  split
  · rename_i q
    exact absurd (Option.some.inj q) hv
  · rfl

theorem enc_ne_undef {e : Ty} (hs : e.solid = true) (xs : List e.M) :
    ∀ v ∈ xs.map (Ty.enc e), v ≠ .sym 0 := by
  intro v hv
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
  exact Ty.enc_solid e x hs

theorem refs_ne_undef (refs : List Nat) : ∀ v ∈ refs.map Value.ref, v ≠ .sym 0 := by
  intro v hv
  obtain ⟨x, -, rfl⟩ := List.mem_map.mp hv
  intro e
  cases e

theorem allAssigned_of {es : List Value} (H : ∀ v ∈ es, v ≠ .sym 0) : allAssigned es = true := by
  simp only [allAssigned, List.all_eq_true]
  intro v hv
  rw [assigned_some (H v hv)]
  rfl

theorem reversePairs_step (es : List Value) (hall : ∀ v ∈ es, v ≠ .sym 0) :
    ∀ (m i : Nat) (cur : List Value), i + m = es.length / 2 → cur.length = es.length →
    (∀ p, p < es.length →
      cur[p]? = if p < i ∨ es.length - i ≤ p then es[es.length - 1 - p]? else es[p]?) →
    Prim.reversePairs cur i m = (true, es.reverse)
  | 0, i, cur, hi, hlen, hcur => by
    simp only [Prim.reversePairs, Prod.mk.injEq, true_and]
    apply List.ext_getElem?
    intro p
    by_cases hp : p < es.length
    · rw [hcur p hp, List.getElem?_reverse hp]
      split
      · rfl
      · rw [show es.length - 1 - p = p by lia]
    · rw [List.getElem?_eq_none (by lia), List.getElem?_eq_none (by simp; lia)]
  | m + 1, i, cur, hi, hlen, hcur => by
    have hiL : i < es.length := by lia
    have hjL : es.length - 1 - i < es.length := by lia
    have ci : cur[i]? = some es[i] := by
      rw [hcur i hiL, ite_eq_right (by lia), List.getElem?_eq_getElem hiL]
    have cj : cur[es.length - 1 - i]? = some es[es.length - 1 - i] := by
      rw [hcur _ hjL, ite_eq_right (by lia), List.getElem?_eq_getElem hjL]
    simp only [Prim.reversePairs, hlen, ci, cj, assigned_some (hall _ (List.getElem_mem hiL)),
      assigned_some (hall _ (List.getElem_mem hjL))]
    refine reversePairs_step es hall m (i + 1) _ (by lia) (by simp [hlen]) ?_
    intro p hp
    by_cases hpj : p = es.length - 1 - i
    · subst hpj
      rw [List.getElem?_set_self (by simp [hlen]; lia), ite_eq_left (Or.inr (by lia)),
        show es.length - 1 - (es.length - 1 - i) = i by lia, List.getElem?_eq_getElem hiL]
    · rw [List.getElem?_set_ne (Ne.symm hpj)]
      by_cases hpi : p = i
      · subst hpi
        rw [List.getElem?_set_self (by rw [hlen]; lia), ite_eq_left (Or.inl (by lia)),
          List.getElem?_eq_getElem hjL]
      · rw [List.getElem?_set_ne (Ne.symm hpi), hcur p hp]
        by_cases hc : p < i ∨ es.length - i ≤ p
        · rw [ite_eq_left hc, ite_eq_left (by lia)]
        · rw [ite_eq_right hc, ite_eq_right (by lia)]

theorem reversePairs_full (es : List Value) (hall : ∀ v ∈ es, v ≠ .sym 0) :
    Prim.reversePairs es 0 (es.length / 2) = (true, es.reverse) :=
  reversePairs_step es hall _ 0 es (by lia) rfl fun p _ => by rw [ite_eq_right (by lia)]

theorem IsVec.reverse_self {α : Type} {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop}
    {xs : List α} {element : Ty} (H : IsVec h r enc ok xs element) :
    IsVec (h.set r (.vec (xs.map enc).reverse element)) r enc ok xs.reverse element :=
  ⟨by rw [List.getElem?_set_self H.lt, List.map_reverse], fun x hx => H.2.1 x (List.mem_reverse.mp hx),
    by simpa using H.2.2⟩

theorem IsVec.reverse_copy {α : Type} {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop}
    {xs : List α} {element : Ty} (H : IsVec h r enc ok xs element) :
    IsVec (h ++ [.vec (xs.map enc).reverse element]) h.length enc ok xs.reverse element :=
  ⟨by simp [List.map_reverse], fun x hx => H.2.1 x (List.mem_reverse.mp hx), by simpa using H.2.2⟩

theorem IsVecVec.reverse_at {α : Type} {h h' : Heap} {r r' : Nat} {refs : List Nat} {enc : α → Value}
    {ok : α → Prop} {xss : List (List α)} {element : Ty} (H : IsVecVec h r refs enc ok xss element)
    (hr : h'[r']? = some (.vec (refs.map Value.ref).reverse (.vectorRef element)))
    (inner : ∀ m, m < xss.length → IsVec h' (refs.getD m 0) enc ok (xss.getD m []) element) :
    IsVecVec h' r' refs.reverse enc ok xss.reverse element := by
  have hl := H.2.1
  refine ⟨by rw [hr, List.map_reverse], by simp [hl], by simpa using H.2.2.1, ?_⟩
  intro m hm
  rw [List.length_reverse] at hm
  have e1 : refs.reverse.getD m 0 = refs.getD (xss.length - 1 - m) 0 := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_reverse (show m < refs.length by lia), hl]
  have e2 : xss.reverse.getD m [] = xss.getD (xss.length - 1 - m) [] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_reverse hm]
  rw [e1, e2]
  exact inner _ (by lia)

theorem symVecReverse_sound (hc : c.Ok) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecReverse vs st).run K) : SymOk c st env K (Prim.vecReverse ws h) := by
  unfold symVecReverse at H
  split at H
  · rename_i k
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨-, -, rfl, hH⟩ := obj_inv hR ha
    revert H hH
    cases st.obj k with
    | none => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H hH
      cases hs : Ty.solid e with
      | false => first | (simp only [hs] at H; exact H.elim) | simp [hs] at H
      | true =>
        simp only [hs] at H
        show SymOk c st env K (Prim.vecReverse [Value.ref r] h)
        simp only [Prim.vecReverse, hH.1, allAssigned_of (enc_ne_undef hs xs), ↓reduceIte]
        obtain ⟨hR', _⟩ := hR.alloc (o := .vec e h.length xs.reverse (.alloc st.time) st.time) hc _
          rfl rfl rfl (IsVec.reverse_copy hH)
        refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
        rw [len]
        exact SObj.enc_of_live (o := .vec e h.length xs.reverse (.alloc st.time) st.time)
          (get_snoc_len st.objs _) (by intro h; cases h)
    | vecvec e r refs xss s n =>
      intro H hH
      show SymOk c st env K (Prim.vecReverse [Value.ref r] h)
      simp only [Prim.vecReverse, hH.1, allAssigned_of (refs_ne_undef refs), ↓reduceIte]
      let reversed := SObj.vecvec e h.length refs.reverse xss.reverse (.alloc st.time) st.time
      obtain ⟨hR', _⟩ := hR.alloc (o := reversed) hc _ rfl rfl rfl
        (IsVecVec.reverse_at hH (h' := h ++ [.vec (refs.map Value.ref).reverse (.vectorRef e)])
          (r' := h.length) (by simp) fun m hm => (hH.2.2.2 m hm).append _)
      refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
      rw [len]
      exact SObj.enc_of_live (o := reversed) (get_snoc_len st.objs _) (by simp [reversed])
  · exact H.elim

theorem symVecReverseInPlace_sound (hc : c.Ok) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecReverseInPlace vs st).run K) : SymOk c st env K (Prim.vecReverseInPlace ws h) := by
  unfold symVecReverseInPlace at H
  split at H
  · rename_i k
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨hk, hne, rfl, hH⟩ := obj_inv hR ha
    revert H hne hH hk
    cases st.obj k with
    | none => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H hk _ hH
      cases hs : Ty.solid e with
      | false => first | (simp only [hs] at H; exact H.elim) | simp [hs] at H
      | true =>
        simp only [hs] at H
        obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
        show SymOk c st env K (Prim.vecReverseInPlace [.ref r] h)
        have run : Prim.vecReverseInPlace [.ref r] h =
            some (.ref r, h.set r (.vec (xs.map (Ty.enc e)).reverse e)) := by
          simp only [Prim.vecReverseInPlace, hH.1, reversePairs_full _ (enc_ne_undef hs xs)]
          rfl
        rw [run]
        have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
          apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
        obtain ⟨hR', -⟩ := hR.write (o' := .vec e r xs.reverse s n) hc hk ⟨rfl, rfl, rfl, rfl⟩
          (by intro h; cases h) (IsVec.reverse_self hH) (Frame.set_self h r _) hap
        exact ⟨_, _, rfl, _, st.write k _, rfl, hR',
          SObj.enc_of_live (St.write_get_self hk) (by intro h; cases h), hK⟩
    | vecvec e r refs xss s n =>
      intro H hk _ hH
      obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
      show SymOk c st env K (Prim.vecReverseInPlace [.ref r] h)
      have run : Prim.vecReverseInPlace [.ref r] h =
          some (.ref r, h.set r (.vec (refs.map Value.ref).reverse (.vectorRef e))) := by
        simp only [Prim.vecReverseInPlace, hH.1, reversePairs_full _ (refs_ne_undef refs)]
        rfl
      rw [run]
      have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
        apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
      let reversed := SObj.vecvec e r refs.reverse xss.reverse (reStamp s) (st.time - 1)
      obtain ⟨a1, a2, a3, a4, a5⟩ := vv_new_ok hR hk reversed rfl rfl rfl
      have hv : IsVecVec (h.set r (.vec (refs.map Value.ref).reverse (.vectorRef e))) r refs.reverse
          (Ty.enc e) (Ty.ok e) xss.reverse e :=
        IsVecVec.reverse_at hH (by rw [List.getElem?_set_self hH.lt]) fun m hm => by
          have Hm := hH.inner_at (m := m) (by rw [hH.2.1]; exact hm)
          exact Hm.set_ne (IsVec.ne_outer hH Hm)
      obtain ⟨hR', -⟩ := hR.write2 (o' := reversed) hc hk rfl (by simp [reversed]) hv
        (Frame.set_self h r _) a1 a2 a3 a4 a5 hap
      exact ⟨_, _, rfl, SVal.obj k, st.write k _, rfl, hR',
        SObj.enc_of_live (St.write_get_self hk) (by simp [reversed]), hK⟩
  · exact H.elim

theorem symVecClear_sound (hc : c.Ok) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecClear vs st).run K) : SymOk c st env K (Prim.vecClear ws h) := by
  unfold symVecClear at H
  split at H
  · rename_i k
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨hk, hne, rfl, hH⟩ := obj_inv hR ha
    revert H hne hH hk
    cases st.obj k with
    | none => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H hk _ hH
      obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
      show SymOk c st env K (Prim.vecClear [.ref r] h)
      simp only [Prim.vecClear, hH.1]
      have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
        apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
      have hv : IsVec (h.set r (.vec [] e)) r (Ty.enc e) (Ty.ok e) [] e :=
        ⟨by rw [List.getElem?_set_self hH.lt]; rfl, by simp, by rw [List.length_nil]; decide⟩
      obtain ⟨hR', -⟩ := hR.write (o' := .vec e r [] s n) hc hk ⟨rfl, rfl, rfl, rfl⟩
        (by intro h; cases h) hv (Frame.set_self h r _) hap
      exact ⟨_, _, rfl, _, st.write k _, rfl, hR',
        SObj.enc_of_live (St.write_get_self hk) (by intro h; cases h), hK⟩
    | vecvec e r refs xss s n =>
      intro H hk _ hH
      obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
      show SymOk c st env K (Prim.vecClear [.ref r] h)
      simp only [Prim.vecClear, hH.1]
      have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
        apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
      let cleared := SObj.vecvec e r [] [] (reStamp s) (st.time - 1)
      obtain ⟨a1, a2, a3, a4, a5⟩ := vv_new_ok hR hk cleared rfl rfl rfl
      have hv : IsVecVec (h.set r (.vec [] (.vectorRef e))) r [] (Ty.enc e) (Ty.ok e) [] e :=
        IsVecVec.empty (by rw [List.getElem?_set_self hH.lt])
      obtain ⟨hR', -⟩ := hR.write2 (o' := cleared) hc hk rfl (by simp [cleared]) hv
        (Frame.set_self h r _) a1 a2 a3 a4 a5 hap
      exact ⟨_, _, rfl, SVal.obj k, st.write k _, rfl, hR',
        SObj.enc_of_live (St.write_get_self hk) (by simp [cleared]), hK⟩
  · exact H.elim

theorem intsOf_map {α : Type} (f : α → Value) (g : α → Int) (hf : ∀ x, (f x).toInt? = some (g x)) :
    ∀ xs : List α, Prim.intsOf (xs.map f) = some (xs.map g)
  | [] => rfl
  | x :: xs => by simp [Prim.intsOf, hf x, intsOf_map f g hf xs]

theorem intElems_sound {h : Heap} {o : SObj} {xs : List Int} (ho : o.Holds h) (H : intElems o = some xs) :
    ∃ es element, h[o.ref]? = some (.vec es element) ∧ Prim.intsOf es = some xs := by
  cases o
  case vec e r ys s n =>
    cases e
    case int u =>
      obtain rfl : ys = xs := Option.some.inj H
      exact ⟨_, _, ho.1, by simpa using intsOf_map (Ty.enc (.int u)) (fun x : Int => x) (fun _ => rfl) ys⟩
    case big =>
      obtain rfl : ys = xs := Option.some.inj H
      exact ⟨_, _, ho.1, by simpa using intsOf_map (Ty.enc .big) (fun x : Int => x) (fun _ => rfl) ys⟩
    all_goals cases H
  all_goals cases H

theorem IntTy.wrap_add_left (t : IntTy) (a x : Int) : t.wrap (t.wrap a + x) = t.wrap (a + x) := by
  unfold IntTy.wrap
  rw [show (a - t.min) % 2 ^ t.bits + t.min + x - t.min = (a - t.min) % 2 ^ t.bits + x by lia,
    Int.emod_add_emod, show a - t.min + x = a + x - t.min by lia]

theorem foldl_wrap_sum (t : IntTy) : ∀ (xs : List Int) (a : Int),
    xs.foldl (fun acc x => t.wrap (acc + x)) (t.wrap a) = t.wrap (a + xs.sum)
  | [], a => by simp
  | x :: xs, a => by
    rw [List.foldl_cons, IntTy.wrap_add_left, foldl_wrap_sum t xs, List.sum_cons, Int.add_assoc]

theorem foldl_wrap_sum_zero (t : IntTy) (xs : List Int) :
    xs.foldl (fun acc x => t.wrap (acc + x)) 0 = t.wrap xs.sum := by
  have := foldl_wrap_sum t xs 0
  rwa [IntTy.wrap_zero, Int.zero_add] at this

theorem foldl_add_sum : ∀ (xs : List Int) (a : Int), xs.foldl (· + ·) a = a + xs.sum
  | [], a => by simp
  | x :: xs, a => by rw [List.foldl_cons, foldl_add_sum xs, List.sum_cons, Int.add_assoc]

theorem symVecSum_sound (t : IntTy) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecSum t vs st).run K) : SymOk c st env K (Prim.vecSum t ws h) := by
  unfold symVecSum at H
  split at H
  · rename_i k
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨-, -, rfl, hH⟩ := obj_inv hR ha
    cases hx : intElems (st.obj k) with
    | none => rw [hx] at H; exact H.elim
    | some xs =>
      obtain ⟨es, element, hes, hxs⟩ := intElems_sound hH hx
      rw [hx] at H
      cases hsg : t.signed
      · rw [hsg] at H
        simp only [Prim.vecSum, hes, hxs, foldl_wrap_sum_zero]
        exact SymOk.pure hR (.int (IntTy.wrap_inRange _ _)) H
      · rw [hsg] at H
        obtain ⟨hin, hK⟩ := H
        simp only [Prim.vecSum, hes, hxs, foldl_wrap_sum_zero, IntTy.wrap_eq_self hin]
        exact SymOk.pure hR (.int hin) hK
  · exact H.elim

theorem symVecBigSum_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecBigSum vs st).run K) : SymOk c st env K (Prim.vecBigSum ws h) := by
  unfold symVecBigSum at H
  split at H
  · rename_i k
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨-, -, rfl, hH⟩ := obj_inv hR ha
    cases hx : intElems (st.obj k) with
    | none => rw [hx] at H; exact H.elim
    | some xs =>
      obtain ⟨es, element, hes, hxs⟩ := intElems_sound hH hx
      rw [hx] at H
      simp only [Prim.vecBigSum, hes, hxs, foldl_add_sum, Int.zero_add]
      exact SymOk.pure hR .big H
  · exact H.elim

theorem foldl_extreme (better : Int → Int → Prop) (step : Int → Int → Int)
    (hstep : ∀ a b, (step a b = a ∨ step a b = b) ∧ better a (step a b) ∧ better b (step a b))
    (htrans : ∀ a b d, better a b → better b d → better a d) (hrefl : ∀ a, better a a) :
    ∀ (rest : List Int) (x : Int),
      rest.foldl step x ∈ x :: rest ∧ ∀ y ∈ x :: rest, better y (rest.foldl step x)
  | [], x => ⟨List.mem_singleton_self x, fun y hy => by rw [List.mem_singleton.mp hy]; exact hrefl x⟩
  | b :: rest, x => by
    obtain ⟨hm, hb⟩ := foldl_extreme better step hstep htrans hrefl rest (step x b)
    obtain ⟨hor, hx, hbx⟩ := hstep x b
    rw [List.foldl_cons]
    refine ⟨?_, fun y hy => ?_⟩
    · rcases List.mem_cons.mp hm with e | e
      · rw [e]
        rcases hor with e' | e' <;> rw [e'] <;> simp
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ e)
    · rcases List.mem_cons.mp hy with rfl | hy
      · exact htrans _ _ _ hx (hb _ (List.mem_cons_self ..))
      · rcases List.mem_cons.mp hy with rfl | hy
        · exact htrans _ _ _ hbx (hb _ (List.mem_cons_self ..))
        · exact hb _ (List.mem_cons_of_mem _ hy)

theorem foldl_maximum : ∀ (rest : List Int) (x : Int),
    rest.foldl (fun a b => if a < b then b else a) x ∈ x :: rest ∧
      ∀ y ∈ x :: rest, y ≤ rest.foldl (fun a b => if a < b then b else a) x :=
  foldl_extreme (fun y m => y ≤ m) _ (fun a b => by split <;> lia) (fun _ _ _ h1 h2 => Int.le_trans h1 h2)
    Int.le_refl

theorem foldl_minimum : ∀ (rest : List Int) (x : Int),
    rest.foldl (fun a b => if b < a then b else a) x ∈ x :: rest ∧
      ∀ y ∈ x :: rest, rest.foldl (fun a b => if b < a then b else a) x ≤ y :=
  foldl_extreme (fun y m => m ≤ y) _ (fun a b => by split <;> lia) (fun _ _ _ h1 h2 => Int.le_trans h2 h1)
    Int.le_refl

theorem symVecExtreme_sound (name : String) (better : Int → Int → Prop) (t : IntTy)
    (step : Int → Int → Int) (P : Prim)
    (hP : ∀ r es element h x rest, h[r]? = some (.vec es element) → Prim.intsOf es = some (x :: rest) →
      P [.ref r] h = some (.int t (rest.foldl step x), h))
    (hspec : ∀ (rest : List Int) x,
      rest.foldl step x ∈ x :: rest ∧ ∀ y ∈ x :: rest, better y (rest.foldl step x))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecExtreme name better t vs st).run K) : SymOk c st env K (P ws h) := by
  unfold symVecExtreme at H
  split at H
  · rename_i k
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨-, -, rfl, hH⟩ := obj_inv hR ha
    revert H hH
    cases st.obj k with
    | vec e r xs s n =>
      cases e
      case int u =>
        intro H hH
        cases hu : IntTy.beqL u t with
        | false => first | (simp only [hu] at H; exact H.elim) | simp [hu] at H
        | true =>
          simp only [hu] at H
          cases IntTy.eq_of_beqL hu
          obtain ⟨hne, H⟩ := H
          obtain ⟨x, rest, rfl⟩ := List.exists_cons_of_ne_nil hne
          show SymOk c st env K (P [.ref r] h)
          have hint : Prim.intsOf ((x :: rest).map (Ty.enc (.int t))) = some (x :: rest) := by
            simpa using intsOf_map (Ty.enc (.int t)) (fun x : Int => x) (fun _ => rfl) (x :: rest)
          rw [hP r _ _ h x rest hH.1 hint]
          obtain ⟨hmem, hbetter⟩ := hspec rest x
          exact SymOk.pure hR (.int (hH.2.1 _ hmem)) (H _ hmem hbetter)
      all_goals intro H; exact H.elim
    | _ => intro H; exact H.elim
  · exact H.elim

theorem symVecContains_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecContains vs st).run K) : SymOk c st env K (Prim.vecContains ws h) := by
  unfold symVecContains at H
  split at H
  · rename_i x k
    obtain ⟨wx, wa, rfl, hx, ha⟩ := Encs.two hvs
    obtain ⟨-, -, rfl, hH⟩ := obj_inv hR ha
    cases hy : SVal.toInt? x with
    | none => rw [hy] at H; exact H.elim
    | some y =>
      cases hxs : intElems (st.obj k) with
      | none => rw [hy, hxs] at H; exact H.elim
      | some xs =>
        rw [hy, hxs] at H
        obtain ⟨es, element, hes, hint⟩ := intElems_sound hH hxs
        have hwy : wx.toInt? = some y := by
          rcases toInt?_enc hy hx with ⟨s, rfl⟩ | rfl <;> rfl
        simp only [Prim.vecContains, hes, hwy, hint]
        exact SymOk.pure hR (.prop (by simp)) H
  · exact H.elim

theorem symVecEq_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symVecEq vs st).run K) : SymOk c st env K (Prim.vecEq ws h) := by
  unfold symVecEq at H
  split at H
  · rename_i j k
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨-, -, rfl, hA⟩ := obj_inv hR ha
    obtain ⟨-, -, rfl, hB⟩ := obj_inv hR hb
    cases hx : intElems (st.obj j) with
    | none => rw [hx] at H; exact H.elim
    | some xs =>
      cases hy : intElems (st.obj k) with
      | none => rw [hx, hy] at H; exact H.elim
      | some ys =>
        rw [hx, hy] at H
        obtain ⟨es, e1, hes, hxs⟩ := intElems_sound hA hx
        obtain ⟨fs, e2, hfs, hys⟩ := intElems_sound hB hy
        simp only [Prim.vecEq, hes, hfs, hxs, hys]
        exact SymOk.pure hR (.prop (by simp)) H
  · exact H.elim

end Vjl.Logic
