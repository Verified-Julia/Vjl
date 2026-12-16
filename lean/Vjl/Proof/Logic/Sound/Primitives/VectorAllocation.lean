/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.NestedVectors

namespace Vjl.Logic

variable {element : Ty}

variable {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop} {vs : List SVal}
  {ws : List Value}

theorem St.Rep.alloc {o : SObj} (hc : c.Ok) (hR : St.Rep c st env h) (ob : Obj)
    (href : o.ref = h.length) (hstamp : o.stamp = .alloc st.time) (hep : o.epoch = st.time)
    (hH : o.Holds (h ++ [ob])) :
    St.Rep c (st.push o) env (h ++ [ob]) ∧ ObjsSub st.objs (st.push o).objs := by
  have hR' := hR.heap (Frame.push (Frame.refl h []) ob)
  refine hR'.push hc hH ?_ (Nat.le_of_eq hep) ?_ ?_ ?_
  · unfold SObj.StampOk; rw [hstamp, href]; exact hR.storage.heapSize
  · intro b hb; rw [hstamp] at hb; cases hb; exact hep.symm
  · intro oj hoj b _ _ hm
    have := SObj.reach_lt (hR.objs_holds oj hoj) _ hm
    lia
  · intro ok hok b hb hlt
    have := (hR.storage.objects ok hok).2.2
    rw [this.2 b hb, hep] at hlt
    exact absurd this.1 (Nat.not_lt.mpr (Nat.le_of_lt hlt))

theorem IsVecVec.copy {α : Type} {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value}
    {ok : α → Prop} {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) :
    IsVecVec (h ++ [.vec (refs.map Value.ref) (.vectorRef element)]) h.length refs enc ok xss element :=
  ⟨by simp, H.2.1, H.2.2.1, fun m hm => (H.2.2.2 m hm).append _⟩

theorem symVecEmpty_sound (e : Ty) (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecEmpty e vs st).run K) :
    SymOk c st env K (Prim.vecEmpty e ws h) := by
  unfold symVecEmpty at H
  split at H
  · rw [Encs.nil_inv hvs]
    obtain ⟨hR', hsub⟩ := hR.alloc (o := .vec e h.length [] (.alloc st.time) st.time) hc (.vec [] e)
      rfl rfl rfl IsVec.new
    refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
    rw [len]
    exact SObj.enc_of_live (o := .vec e h.length [] (.alloc st.time) st.time)
      (get_snoc_len st.objs _) (by intro h; cases h)
  · exact H.elim

theorem symVecEmptyVV_sound (e : Ty) (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecEmptyVV e vs st).run K) :
    SymOk c st env K (Prim.vecEmpty (.vectorRef e) ws h) := by
  unfold symVecEmptyVV at H
  split at H
  · rw [Encs.nil_inv hvs]
    obtain ⟨hR', hsub⟩ := hR.alloc (o := .vecvec e h.length [] [] (.alloc st.time) st.time) hc (.vec [] (.vectorRef e))
      rfl rfl rfl IsVecVec.new
    refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
    rw [len]
    exact SObj.enc_of_live (o := .vecvec e h.length [] [] (.alloc st.time) st.time)
      (get_snoc_len st.objs _) (by intro h; cases h)
  · exact H.elim

theorem symVecCopy_sound (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecCopy vs st).run K) :
    SymOk c st env K (Prim.vecCopy ws h) := by
  unfold symVecCopy at H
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
      show SymOk c st env K (Prim.vecCopy [Value.ref r] h)
      simp only [Prim.vecCopy, hH.1]
      obtain ⟨hR', _⟩ := hR.alloc (o := .vec e h.length xs (.alloc st.time) st.time) hc _
        rfl rfl rfl (IsVec.copy hH)
      refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
      rw [len]
      exact SObj.enc_of_live (o := .vec e h.length xs (.alloc st.time) st.time)
        (get_snoc_len st.objs _) (by intro h; cases h)
    | vecvec e r refs xss s n =>
      intro H _ hH
      show SymOk c st env K (Prim.vecCopy [Value.ref r] h)
      simp only [Prim.vecCopy, hH.1]
      obtain ⟨hR', _⟩ := hR.alloc (o := .vecvec e h.length refs xss (.alloc st.time) st.time) hc _
        rfl rfl rfl (IsVecVec.copy hH)
      refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
      rw [len]
      exact SObj.enc_of_live (o := .vecvec e h.length refs xss (.alloc st.time) st.time)
        (get_snoc_len st.objs _) (by intro h; cases h)
  · exact H.elim

theorem IsVecVec.slice {α : Type} {h : Heap} {r : Nat} {refs : List Nat} {enc : α → Value}
    {ok : α → Prop} {xss : List (List α)} (H : IsVecVec h r refs enc ok xss element) (a b : Int) :
    IsVecVec (h ++ [.vec (Vjl.slice (refs.map Value.ref) a b) (.vectorRef element)]) h.length
      (Vjl.slice refs a b) enc ok (Vjl.slice xss a b) element := by
  refine ⟨by simp [Vjl.slice, List.map_take, List.map_drop], by simp [H.2.1], ?_, ?_⟩
  · have len := H.2.2.1
    have le : (Vjl.slice xss a b).length ≤ xss.length := by
      rw [length_slice]
      exact Nat.le_trans (Nat.min_le_right _ _) (Nat.sub_le _ _)
    exact ⟨Int.le_trans (by decide : IntTy.i64.min ≤ 0) (Int.natCast_nonneg _), Int.le_trans (Int.ofNat_le.mpr le) len.2⟩
  · intro k hk
    simp only [length_slice] at hk
    have inTake := Nat.lt_of_lt_of_le hk (Nat.min_le_left _ _)
    have inSource : (a - 1).toNat + k < xss.length := by
      have := Nat.lt_of_lt_of_le hk (Nat.min_le_right _ _)
      lia
    simpa only [Vjl.slice, List.getD_eq_getElem?_getD, List.getElem?_take_of_lt inTake, List.getElem?_drop] using
      (H.2.2.2 _ inSource).append (.vec (Vjl.slice (refs.map Value.ref) a b) (.vectorRef element))

theorem symVecSlice_sound (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecSlice vs st).run K) :
    SymOk c st env K (Prim.vecSlice ws h) := by
  unfold symVecSlice at H
  split at H
  · rename_i k g s a s' b
    obtain ⟨wa, wr, rfl, ha, hr⟩ := Encs.two hvs
    obtain ⟨wx, wy, rfl, hx, hy⟩ := Enc.pair_int_inv hr
    obtain ⟨rfl, -⟩ := Enc.int_inv hx
    obtain ⟨rfl, -⟩ := Enc.int_inv hy
    obtain ⟨-, hne, rfl, hH⟩ := obj_inv hR ha
    revert H hne hH
    cases st.obj k with
    | none => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H _ hH
      obtain ⟨hb, H⟩ := H
      show SymOk c st env K (Prim.vecSlice [Value.ref r, _] h)
      simp only [Prim.vecSlice, hH.1, List.length_map, ite_eq_left hb]
      obtain ⟨hR', _⟩ := hR.alloc (o := .vec e h.length (slice xs a b) (.alloc st.time) st.time) hc _
        rfl rfl rfl (IsVec.slice hH a b)
      refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
      rw [len]
      exact SObj.enc_of_live (o := .vec e h.length (slice xs a b) (.alloc st.time) st.time)
        (get_snoc_len st.objs _) (by intro h; cases h)
    | vecvec e r refs xss s n =>
      intro H _ hH
      obtain ⟨hb, H⟩ := H
      show SymOk c st env K (Prim.vecSlice [Value.ref r, _] h)
      simp only [Prim.vecSlice, hH.1, List.length_map, hH.2.1, ite_eq_left hb]
      let rowSlice := SObj.vecvec e h.length (slice refs a b) (slice xss a b) (.alloc st.time) st.time
      obtain ⟨hR', _⟩ := hR.alloc (o := rowSlice) hc _ rfl rfl rfl (IsVecVec.slice hH a b)
      refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
      rw [len]
      exact SObj.enc_of_live (o := rowSlice) (get_snoc_len st.objs _) (by simp [rowSlice])
  · exact H.elim

theorem innerStamp_ok {h₀ : Heap} {e e' : Ty} {r ρ : Nat} {refs : List Nat} {xss : List (List e.M)}
    {ys : List e'.M} {s : Stamp} {n m : Nat} (H : (SObj.vecvec e r refs xss s n).StampOk h₀)
    (hρ : ρ ∈ refs) : (SObj.vec e' ρ ys (innerStamp s) m).StampOk h₀ := by
  unfold SObj.StampOk at H ⊢
  cases s with
  | entry =>
    intro q hq
    rw [List.mem_singleton.mp hq]
    exact H ρ (List.mem_cons_of_mem _ hρ)
  | _ => trivial

theorem symVecGet_sound (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecGet vs st).run K) :
    SymOk c st env K (Prim.vecGet ws h) := by
  unfold symVecGet symVecRead at H
  split at H
  · rename_i k ti i
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨hk, hne, rfl, hH⟩ := obj_inv hR ha
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    revert H hne hH hk
    cases hobj : st.obj k with
    | none => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H _ _ hH
      cases hs : Ty.solid e with
      | false => first | (simp only [hs] at H; exact H.elim) | simp [hs] at H
      | true =>
      simp only [hs] at H
      obtain ⟨hb, hK⟩ := H
      show SymOk c st env K (Prim.vecGet [Value.ref r, .int ti i] h)
      simp only [Prim.vecGet, hH.1]
      rw [@vget_map _ (Ty.inh e) _ _ _ (fun x => Ty.enc_solid e x hs), ite_eq_left hb]
      exact SymOk.pure hR (Ty.sval_enc _ e _ (hH.2.1 _ (@idx_mem _ (Ty.inh e) _ _ hb.1 hb.2))) hK
    | vecvec e r refs xss s' n =>
      intro H hk _ hH
      obtain ⟨hb, hK⟩ := H
      show SymOk c st env K (Prim.vecGet [Value.ref r, .int ti i] h)
      simp only [Prim.vecGet, hH.1]
      have hb' : 1 ≤ i ∧ i ≤ (refs.length : Int) := by rw [hH.2.1]; exact hb
      rw [vget_map _ _ _ (fun x => by intro e; cases e), ite_eq_left hb']
      have hmem : refs⟦i⟧ ∈ refs := idx_mem hb'.1 hb'.2
      have hP := (hR.storage.objects _ (List.mem_of_getElem? hk)).2
      have hP2 : ∀ ok ∈ st.objs, ∀ b, ok.stamp = .alloc b → n < b → ok.ref ∉ [refs⟦i⟧] := by
        intro ok hok b hb hlt hm
        obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hok
        have := hR.storage.freshApart k j _ ok hk hj b hb hlt
        rw [List.mem_singleton.mp hm] at this
        exact this (List.mem_cons_of_mem _ hmem)
      obtain ⟨hR', -⟩ := hR.push (o := .vec e (refs⟦i⟧) (@idx _ instInhabitedList xss i) (innerStamp s') n)
        hc (IsVecVec.inner hH hb.1 hb.2) (innerStamp_ok hP.1 hmem) (Nat.le_of_lt hP.2.1)
        (fun b hb => by cases s' <;> cases hb) (fun _ _ b hb => by cases s' <;> cases hb) hP2
      refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, hK⟩
      rw [len]
      exact SObj.enc_of_live (o := .vec e (refs⟦i⟧) (@idx _ instInhabitedList xss i) (innerStamp s') n)
        (get_snoc_len st.objs _) (by intro h; cases h)
  · exact H.elim

private theorem iterResult_sound {r k n : Nat} {es : List Value} {element : Ty} {ti : IntTy}
    {i : Int} {v : SVal} {next : St} (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs [.obj k, .int ti i] [.ref r, .int ti i])
    (hr : h[r]? = some (.vec es element)) (size : es.length = n)
    (get : symVecGet [.obj k, .int ti i] st = .obl .bounds "" (1 ≤ i ∧ i ≤ (n : Int)) (.ok v next))
    (H : (iterResult st n i v next).run K) : SymOk c st env K (Prim.vecIter [.ref r, .int ti i] h) := by
  by_cases inside : 1 ≤ i ∧ i ≤ (n : Int)
  · obtain ⟨succ, cont⟩ := H.1 inside
    have read : (symVecGet [.obj k, .int ti i] st).run (fun x s => K (.tuple [x, .int .i64 (i + 1)]) s) := by
      rw [get]
      exact ⟨inside, cont⟩
    obtain ⟨w, h', raw, x, s, regs, rep, enc, done⟩ := symVecGet_sound hc hR hvs read
    simp only [Prim.vecGet, hr] at raw
    simp only [Prim.vecIter, hr, size, ite_eq_left inside]
    cases hw : vget es i with
    | none => simp [hw, withHeap] at raw
    | some val =>
      simp [hw, withHeap] at raw
      obtain ⟨rfl, rfl⟩ := raw
      exact ⟨_, _, rfl, _, _, regs, rep, .tuple (.cons enc (.cons (.int succ) .nil)), done⟩
  · simp only [Prim.vecIter, hr, size, ite_eq_right inside]
    exact SymOk.pure hR .nothing (H.2 inside)

theorem symVecIter_sound (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecIter vs st).run K) :
    SymOk c st env K (Prim.vecIter ws h) := by
  unfold symVecIter symVecRead at H
  split at H
  · rename_i k ti i
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨hk, hne, rfl, hH⟩ := obj_inv hR ha
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    revert H hH
    cases obj : st.obj k with
    | none => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H hH
      rw [obj] at hvs
      cases solid : Ty.solid e with
      | false => simp only [solid] at H; exact H.elim
      | true =>
        simp only [solid] at H
        exact iterResult_sound hc hR hvs hH.1 (List.length_map ..)
          (by simp [symVecGet, symVecRead, obj, solid]) H
    | vecvec e r refs xss s n =>
      intro H hH
      rw [obj] at hvs
      exact iterResult_sound hc hR hvs hH.1 (by simpa using hH.2.1)
        (by simp [symVecGet, symVecRead, obj]) H
  · exact H.elim

theorem symVecSet_sound (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecSet vs st).run K) :
    SymOk c st env K (Prim.vecSet ws h) := by
  unfold symVecSet at H
  split at H
  · rename_i k v ti i
    obtain ⟨wa, wv, wb, rfl, ha, hv, hb⟩ := Encs.three hvs
    obtain ⟨hk, hne, rfl, hH⟩ := obj_inv hR ha
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    revert H hne hH hk
    cases st.obj k with
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H hk _ hH
      dsimp only at H
      cases hx : Ty.ofSValP e v with
      | none => rw [hx] at H; exact (H : False).elim
      | some x =>
        rw [hx] at H
        obtain ⟨hbnd, H⟩ := H
        obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
        obtain ⟨rfl, hok⟩ := Ty.ofSValP_sound e hx hv
        show SymOk c st env K (Prim.vecSet [.ref r, Ty.enc e x, .int ti i] h)
        simp only [Prim.vecSet, hH.1, List.length_map, ite_eq_left hbnd]
        rw [← List.map_set]
        have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
          apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
        obtain ⟨hR', -⟩ := hR.write (o' := .vec e r (xs.set (i - 1).toNat x) s n) hc hk
          ⟨rfl, rfl, rfl, rfl⟩ (by intro h; cases h) (IsVec.set_self hH hok) (Frame.set_self h r _) hap
        exact ⟨_, _, rfl, _, st.write k _, rfl, hR', SObj.enc_of_live (St.write_get_self hk) (by intro h; cases h), hK⟩
    | vecvec e r refs xss s n =>
      intro H hk _ hH
      exact symVVSet_sound hc hR hk hH hv ti i H
    | none => intro H; exact H.elim
  · exact H.elim

theorem fixedInts_encode (t : IntTy) (xs : List Int) :
    Prim.fixedInts t (xs.map (Value.int t)) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [Prim.fixedInts, ih]

theorem symVecSort_sound (t : IntTy) (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecSort t vs st).run K) :
    SymOk c st env K (Prim.vecSort t ws h) := by
  unfold symVecSort at H
  split at H
  · rename_i k
    obtain ⟨_, rfl, ha⟩ := Encs.one hvs
    obtain ⟨hk, hne, rfl, hH⟩ := obj_inv hR ha
    revert H hne hH hk
    cases st.obj k with
    | none | cell | vecvec => intro H; exact H.elim
    | vec e r xs s n =>
      cases e <;> try (intro H; exact H.elim)
      rename_i u
      intro H hk _ hH
      by_cases same : u = t
      · simp only [same, ↓reduceIte] at H
        subst u
        obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
        show SymOk c st env K (Prim.vecSort t [.ref r] h)
        have run : Prim.vecSort t [.ref r] h =
            some (.ref r, h.set r (.vec (xs.mergeSort.map (Value.int t)) (.int t))) := by
          simp [Prim.vecSort, hH.1, Ty.enc, fixedInts_encode]
        rw [run]
        have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
          apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
        let sorted : List Int := xs.mergeSort (fun a b : Int => decide (a ≤ b))
        have holds : IsVec (h.set r (.vec (sorted.map (Value.int t)) (.int t))) r
            (Ty.enc (.int t)) (Ty.ok (.int t)) sorted (.int t) :=
          ⟨by rw [List.getElem?_set_self hH.lt]; rfl,
            fun x hx => hH.2.1 x (List.mem_mergeSort.mp hx), by simpa only [sorted, List.length_mergeSort] using hH.2.2⟩
        obtain ⟨hR', _⟩ := hR.write (o' := .vec (.int t) r sorted s n)
          (h' := h.set r (.vec (sorted.map (Value.int t)) (.int t))) hc hk
          ⟨rfl, rfl, rfl, rfl⟩ (by intro h; cases h) holds (Frame.set_self h r _) hap
        exact ⟨_, _, rfl, _, st.write k _, rfl, hR', SObj.enc_of_live (St.write_get_self hk) (by intro h; cases h), hK⟩
      · simp only [same, ↓reduceIte] at H
        exact H.elim
  · exact H.elim

theorem symVecPush_sound (maxLength : Int) (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecPush maxLength vs st).run K) :
    SymOk c st env K (Prim.vecPush maxLength ws h) := by
  unfold symVecPush at H
  split at H
  · rename_i k v
    obtain ⟨wa, wv, rfl, ha, hv⟩ := Encs.two hvs
    obtain ⟨hk, hne, rfl, hH⟩ := obj_inv hR ha
    revert H hne hH hk
    cases st.obj k with
    | cell => intro H; exact H.elim
    | vec e r xs s n =>
      intro H hk _ hH
      dsimp only at H
      cases hx : Ty.ofSValP e v with
      | none => rw [hx] at H; exact (H : False).elim
      | some x =>
        rw [hx] at H
        obtain ⟨hbnd, H⟩ := H
        obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
        obtain ⟨rfl, hok⟩ := Ty.ofSValP_sound e hx hv
        show SymOk c st env K (Prim.vecPush maxLength [.ref r, Ty.enc e x] h)
        simp only [Prim.vecPush, hH.1, List.length_map, ite_eq_left hbnd]
        have em : List.map (Ty.enc e) xs ++ [Ty.enc e x] = (xs ++ [x]).map (Ty.enc e) := by simp
        rw [em]
        have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
          apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
        have hl : IntTy.i64.InRange ((xs.length + 1 : Nat) : Int) := by
          have hi := Int.lt_of_lt_of_le hbnd (Int.min_le_right maxLength IntTy.i64.max)
          exact ⟨Int.le_trans (by decide : IntTy.i64.min ≤ 0) (by lia), by lia⟩
        obtain ⟨hR', -⟩ := hR.write (o' := .vec e r (xs ++ [x]) s n) hc hk
          ⟨rfl, rfl, rfl, rfl⟩ (by intro h; cases h) (IsVec.push_self hH hok hl) (Frame.set_self h r _) hap
        exact ⟨_, _, rfl, _, st.write k _, rfl, hR', SObj.enc_of_live (St.write_get_self hk) (by intro h; cases h), hK⟩
    | vecvec e r refs xss s n =>
      intro H hk _ hH
      exact symVVPush_sound maxLength hc hR hk hH hv H
    | none => intro H; exact H.elim
  · exact H.elim

theorem IsVec.fill {α : Type} {h : Heap} {enc : α → Value} {ok : α → Prop} {x : α} {n : Nat} (hx : ok x)
    (hl : IntTy.i64.InRange (n : Int)) :
    IsVec (h ++ [.vec ((List.replicate n x).map enc) element]) h.length enc ok (List.replicate n x) element :=
  ⟨by simp, fun y hy => by rw [List.eq_of_mem_replicate hy]; exact hx, by simpa using hl⟩

theorem IsVec.dropLast_self {α : Type} {h : Heap} {r : Nat} {enc : α → Value} {ok : α → Prop}
    {xs : List α} (H : IsVec h r enc ok xs element) :
    IsVec (h.set r (.vec (xs.dropLast.map enc) element)) r enc ok xs.dropLast element := by
  refine ⟨by rw [List.getElem?_set_self H.lt], fun y hy => H.2.1 y (List.dropLast_subset _ hy), ?_⟩
  have := H.2.2
  unfold IntTy.InRange at this ⊢
  simp only [List.length_dropLast, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at this ⊢
  lia

theorem vecValues_sound {objs : List SObj} (e : Ty) : ∀ {vs ws xs}, SVal.Encs objs vs ws →
    vecValues e vs = some xs → ws = xs.map (Ty.enc e) ∧ ∀ x ∈ xs, Ty.ok e x
  | [], _, _, .nil, h => by cases h; simp
  | v :: vs, _, _, .cons hv hs, h => by
    simp only [vecValues] at h
    split at h
    · rename_i x ys hx hys
      cases h
      obtain ⟨rfl, hok⟩ := Ty.ofSValP_sound e hx hv
      obtain ⟨rfl, hoks⟩ := vecValues_sound e hs hys
      exact ⟨rfl, List.forall_mem_cons.mpr ⟨hok, hoks⟩⟩
    · cases h

theorem symVecOf_sound (e : Ty) (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecOf e vs st).run K) :
    SymOk c st env K (Prim.vecOf e ws h) := by
  unfold symVecOf at H
  split at H
  · rename_i xs hx
    obtain ⟨rfl, hoks⟩ := vecValues_sound e hvs hx
    obtain ⟨hlen, H⟩ := H
    rw [len] at hlen
    have hh : IsVec (h ++ [.vec (xs.map (Ty.enc e)) e]) h.length (Ty.enc e) (Ty.ok e) xs e :=
      ⟨by simp, hoks, hlen⟩
    obtain ⟨hR', _⟩ := hR.alloc (o := .vec e h.length xs (.alloc st.time) st.time)
      hc _ rfl rfl rfl hh
    simp only [Prim.vecOf, List.length_map, ite_eq_left hlen.2]
    refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
    rw [len]
    exact SObj.enc_of_live (o := .vec e h.length xs (.alloc st.time) st.time)
      (get_snoc_len st.objs _) (by intro h; cases h)
  · exact H.elim

theorem symVecFill_sound (e : Ty) (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecFill e vs st).run K) :
    SymOk c st env K (Prim.vecFill e ws h) := by
  unfold symVecFill at H
  split at H
  · rename_i v n
    obtain ⟨wv, wn, rfl, hv, hn⟩ := Encs.two hvs
    obtain ⟨rfl, hnr⟩ := Enc.int_inv hn
    cases hx : Ty.ofSValP e v with
    | none => rw [hx] at H; exact (H : False).elim
    | some x =>
      rw [hx] at H
      obtain ⟨h0, H⟩ := H
      obtain ⟨rfl, hok⟩ := Ty.ofSValP_sound e hx hv
      have hl : IntTy.i64.InRange ((n.toNat : Nat) : Int) := by rw [Int.toNat_of_nonneg h0]; exact hnr
      obtain ⟨hR', -⟩ := hR.alloc (o := .vec e h.length (List.replicate n.toNat x) (.alloc st.time) st.time)
        hc (.vec ((List.replicate n.toNat x).map (Ty.enc e)) e) rfl rfl rfl (IsVec.fill hok hl)
      show SymOk c st env K (Prim.vecFill e [Ty.enc e x, .int .i64 n] h)
      simp only [Prim.vecFill, ite_eq_left h0]
      rw [show List.replicate n.toNat (Ty.enc e x) = (List.replicate n.toNat x).map (Ty.enc e) by simp]
      refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
      rw [len]
      exact SObj.enc_of_live (o := .vec e h.length (List.replicate n.toNat x) (.alloc st.time) st.time)
        (get_snoc_len st.objs _) (by intro h; cases h)
  · exact H.elim

theorem band_eq_true {a b : Bool} (h : band a b = true) : a = true ∧ b = true := by
  cases a <;> cases b <;> simp_all [band]

mutual
theorem _root_.Vjl.Junk.bits_sound : ∀ (k : Junk) (u : Nat), k.total = true →
    ∃ x : k.ty.M, k.bits u = some (Ty.enc k.ty x) ∧ Ty.ok k.ty x
  | .int t, u, _ => ⟨t.wrap u, rfl, IntTy.wrap_inRange _ _⟩
  | .bool, _, h => by simp [Junk.total] at h
  | .float, u, _ => ⟨Binary64.ofBits u.toUInt64, rfl, trivial⟩
  | .tuple ks, u, h => by
    obtain ⟨xs, hx, hok⟩ := Junk.bitsList_sound ks u h
    exact ⟨xs, by simp only [Junk.bits, hx, Option.map_some]; rfl, hok⟩
  | .struct g ks, u, h => by
    obtain ⟨xs, hx, hok⟩ := Junk.bitsList_sound ks u h
    exact ⟨xs, by simp only [Junk.bits, hx, Option.map_some]; rfl, hok⟩
  | .offset o k, u, h => Junk.bits_sound k (u / 2 ^ (8 * o)) h
  | .element _ k, u, h => Junk.bits_sound k u h

theorem _root_.Vjl.Junk.bitsList_sound : ∀ (ks : List Junk) (u : Nat), Junk.totals ks = true →
    ∃ xs : Ty.Ms (Junk.tys ks), Junk.bitsList ks u = some (Ty.encs (Junk.tys ks) xs) ∧
      Ty.oks (Junk.tys ks) xs
  | [], _, _ => ⟨(), rfl, trivial⟩
  | k :: ks, u, h => by
    obtain ⟨h1, h2⟩ := band_eq_true h
    obtain ⟨x, hx, hok⟩ := Junk.bits_sound k u h1
    obtain ⟨xs, hxs, hoks⟩ := Junk.bitsList_sound ks u h2
    exact ⟨(x, xs), by simp only [Junk.bitsList, hx, hxs]; rfl, hok, hoks⟩
end

theorem _root_.Vjl.Junk.value_sound (k : Junk) (hk : k.valueTotal = true) (z : Int) :
    ∃ x : k.ty.M, k.value z = some (Ty.enc k.ty x) ∧ Ty.ok k.ty x := by
  cases k with
  | int t => exact ⟨t.wrap z, rfl, IntTy.wrap_inRange _ _⟩
  | bool => exact ⟨z % 2 == 0, rfl, trivial⟩
  | float => exact ⟨Binary64.ofBits z.toNat.toUInt64, rfl, trivial⟩
  | tuple ks => exact Junk.bits_sound (.tuple ks) z.toNat hk
  | struct g ks => exact Junk.bits_sound (.struct g ks) z.toNat hk
  | offset o k => exact Junk.bits_sound (.offset o k) z.toNat hk
  | element n k => exact Junk.bits_sound (.element n k) z.toNat hk

theorem _root_.Vjl.Junk.cells_sound (k : Junk) (a : Nat) (hk : k.valueTotal = true) :
    ∀ is : List Nat, ∃ xs : List k.ty.M, k.cells a is = some (xs.map (Ty.enc k.ty)) ∧
      xs.length = is.length ∧ ∀ x ∈ xs, Ty.ok k.ty x
  | [] => ⟨[], rfl, rfl, by simp⟩
  | i :: is => by
    obtain ⟨x, hx, hok⟩ := k.value_sound hk (junk a i)
    obtain ⟨xs, hxs, hlen, hoks⟩ := Junk.cells_sound k a hk is
    refine ⟨x :: xs, by simp only [Junk.cells, hx, hxs, List.map_cons], by simp [hlen], ?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with rfl | hy
    · exact hok
    · exact hoks y hy

theorem symVecJunk_sound (k : Junk) (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecJunk k vs st).run K) :
    SymOk c st env K (Prim.vecJunk k ws h) := by
  unfold symVecJunk at H
  split at H
  · rename_i n
    obtain ⟨wn, rfl, hn⟩ := Encs.one hvs
    obtain ⟨rfl, hnr⟩ := Enc.int_inv hn
    split at H
    · rename_i hk
      obtain ⟨h0, H⟩ := H
      obtain ⟨xs, hcells, hlen, hok⟩ := k.cells_sound h.length hk (List.range n.toNat)
      rw [List.length_range] at hlen
      have H := H xs ⟨hlen, hok⟩
      have hl : IntTy.i64.InRange ((xs.length : Nat) : Int) := by
        rw [hlen, Int.toNat_of_nonneg h0]; exact hnr
      obtain ⟨hR', -⟩ := hR.alloc (o := .vec k.ty h.length xs (.alloc st.time) st.time)
        hc (.vec (xs.map (Ty.enc k.ty)) k.ty) rfl rfl rfl ⟨by simp, hok, hl⟩
      show SymOk c st env K (Prim.vecJunk k [.int .i64 n] h)
      simp only [Prim.vecJunk, ite_eq_left h0, hcells, Option.map_some]
      refine ⟨_, _, rfl, _, st.push _, rfl, hR', ?_, H h.length⟩
      rw [len]
      exact SObj.enc_of_live (o := .vec k.ty h.length xs (.alloc st.time) st.time)
        (get_snoc_len st.objs _) (by intro h; cases h)
    · exact H.elim
  · exact H.elim

theorem symVecPop_sound (hc : c.Ok) (hR : St.Rep c st env h)
    (hvs : SVal.Encs st.objs vs ws) (H : (symVecPop vs st).run K) :
    SymOk c st env K (Prim.vecPop ws h) := by
  unfold symVecPop at H
  split at H
  · rename_i k
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨hk, hne, rfl, hH⟩ := obj_inv hR ha
    revert H hne hH hk
    cases st.obj k with
    | vec e r xs s n =>
      intro H hk _ hH
      cases hs : Ty.solid e with
      | false => first | (simp only [hs] at H; exact H.elim) | simp [hs] at H
      | true =>
      simp only [hs] at H
      obtain ⟨hxs, H⟩ := H
      obtain ⟨hal, hK⟩ := aliasOut_run _ k 0 st.objs _ K H
      have hlen : 0 < xs.length := List.length_pos_iff.2 hxs
      have hlast : (xs.map (Ty.enc e)).getLast? = some (Ty.enc e (@idx _ (Ty.inh e) xs xs.length)) := by
        rw [List.getLast?_map, List.getLast?_eq_getElem?]
        unfold idx
        rw [List.getD_eq_getElem?_getD, show ((xs.length : Int) - 1).toNat = xs.length - 1 by lia,
          List.getElem?_eq_getElem (by lia)]
        rfl
      show SymOk c st env K (Prim.vecPop [.ref r] h)
      have hdef : assigned (some (Ty.enc e (@idx _ (Ty.inh e) xs xs.length))) =
          some (Ty.enc e (@idx _ (Ty.inh e) xs xs.length)) := by
        have := Ty.enc_solid e (@idx _ (Ty.inh e) xs xs.length) hs
        unfold assigned
        split
        · rename_i q; exact absurd (Option.some.inj q) this
        · rfl
      simp only [Prim.vecPop, hH.1, hlast, hdef, ← List.map_dropLast]
      have hap : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj hjk hj =>
        apart_of_alias hR hj hk (by intro h; cases h) (hal j oj hj (by lia))
      obtain ⟨hR', -⟩ := hR.write (o' := .vec e r xs.dropLast s n) hc hk
        ⟨rfl, rfl, rfl, rfl⟩ (by intro h; cases h) (IsVec.dropLast_self hH) (Frame.set_self h r _) hap
      have hmem : @idx _ (Ty.inh e) xs xs.length ∈ xs := @idx_mem _ (Ty.inh e) _ _ (by lia) (Int.le_refl _)
      exact ⟨_, _, rfl, _, st.write k _, rfl, hR', Ty.sval_enc _ e _ (hH.2.1 _ hmem), hK⟩
    | vecvec => intro H; exact H.elim
    | cell => intro H; exact H.elim
    | none => intro H; exact H.elim
  · exact H.elim

end Vjl.Logic
