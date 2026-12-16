/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.VectorAllocation

namespace Vjl.Logic

private theorem append_length {limit delta : Int} {old added : Nat} (oldFits : IntTy.i64.InRange old)
    (fits : Prim.appendFits limit delta old added) : IntTy.i64.InRange ((old + added : Nat) : Int) := by
  rcases fits with empty | ⟨_, size⟩
  · simpa [empty] using oldFits
  · exact ⟨Int.le_trans (by decide : IntTy.i64.min ≤ 0) (Int.natCast_nonneg _),
      Int.le_trans size (Int.min_le_right ..)⟩

private theorem getD_left {α} (l r : List α) (fallback : α) {j : Nat} (before : j < l.length) :
    (l ++ r).getD j fallback = l.getD j fallback := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left before]

private theorem getD_right {α} (l r : List α) (fallback : α) {j : Nat} (after : l.length ≤ j) :
    (l ++ r).getD j fallback = r.getD (j-l.length) fallback := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_append_right after]

private theorem concat_row {e : Ty} {h : Heap} {r q : Nat} {rs qs : List Nat} {xs ys : List (List e.M)}
    (dst : IsVecVec h r rs (Ty.enc e) (Ty.ok e) xs e) (src : IsVecVec h q qs (Ty.enc e) (Ty.ok e) ys e)
    (j : Nat) (hj : j < (xs ++ ys).length) :
    IsVec h ((rs ++ qs).getD j 0) (Ty.enc e) (Ty.ok e) ((xs ++ ys).getD j []) e := by
  have dr := dst.2.1
  simp only [List.length_append] at hj
  by_cases before : j < xs.length
  · rw [getD_left _ _ _ (by lia : j < rs.length), getD_left _ _ _ before]
    exact dst.2.2.2 j before
  · rw [getD_right _ _ _ (by lia : rs.length ≤ j), getD_right _ _ _ (by lia : xs.length ≤ j), dr]
    exact src.2.2.2 (j-xs.length) (by lia)

private theorem append_outer {e : Ty} {h : Heap} {r q : Nat} {rs qs : List Nat} {xs ys : List (List e.M)}
    (dst : IsVecVec h r rs (Ty.enc e) (Ty.ok e) xs e) (src : IsVecVec h q qs (Ty.enc e) (Ty.ok e) ys e)
    (size : IntTy.i64.InRange ((xs.length + ys.length : Nat) : Int)) :
    IsVecVec (h.set r (.vec ((rs ++ qs).map Value.ref) (.vectorRef e))) r (rs ++ qs)
      (Ty.enc e) (Ty.ok e) (xs ++ ys) e := by
  refine ⟨by simp [List.getElem?_set_self dst.lt], by simp [dst.2.1, src.2.1], by simpa using size, ?_⟩
  intro j hj
  have cell := concat_row dst src j hj
  exact cell.set_ne (IsVec.ne_outer dst cell)

variable {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop}

private theorem rows_inv (hR : St.Rep c st env h) {e : Ty} {v : SVal} {w : Value} {q : Nat}
    {qs : List Nat} {ys : List (List e.M)} (hv : SVal.Enc st.objs v w)
    (found : vectorRowsOf e st v = some (q, qs, ys)) : w = .ref q ∧ IsVecVec h q qs (Ty.enc e) (Ty.ok e) ys e := by
  cases v <;> simp only [vectorRowsOf] at found <;> try (cases found; done)
  obtain ⟨_, typed, eq⟩ := Option.map_eq_some_iff.mp found
  cases eq
  obtain ⟨_, _, rfl, holds⟩ := obj_inv hR hv
  obtain ⟨_, _, _, _, obj⟩ := SObj.vecvecAs_eq typed
  rw [obj] at holds ⊢
  exact ⟨rfl, holds⟩

theorem symVecAppend_sound (limit delta : Int) (hc : c.Ok) (hR : St.Rep c st env h)
    {vs ws} (args : SVal.Encs st.objs vs ws) (run : (symVecAppend limit delta vs st).run K) :
    SymOk c st env K (Prim.vecAppend limit delta ws h) := by
  unfold symVecAppend at run
  split at run
  · rename_i k source
    obtain ⟨dst, src, rfl, dstArg, srcArg⟩ := Encs.two args
    obtain ⟨slot, active, rfl, dest⟩ := obj_inv hR dstArg
    revert run active dest slot
    cases obj : st.obj k with
    | none | cell => intro run; exact run.elim
    | vec e r xs s n =>
      intro run slot _ dst
      dsimp only at run
      split at run
      · rename_i q ys sourceFound
        obtain ⟨rfl, src⟩ := inner_inv hR srcArg sourceFound
        obtain ⟨bound, effects⟩ := run
        obtain ⟨apart, next⟩ := aliasOut_run _ k 0 st.objs _ K effects
        change SymOk c st env K (Prim.vecAppend limit delta [.ref r, .ref q] h)
        simp only [Prim.vecAppend, dst.1, src.1, List.length_map, ite_eq_left bound, ← List.map_append]
        have separated : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj diff hj =>
          apart_of_alias hR hj slot (by intro eq; cases eq) (by simpa only [obj] using apart j oj hj (by lia))
        have lengthOk := append_length dst.2.2 bound
        have valid : IsVec (h.set r (.vec ((xs ++ ys).map (Ty.enc e)) e)) r (Ty.enc e) (Ty.ok e) (xs ++ ys) e :=
          ⟨by simp [List.getElem?_set_self dst.lt], fun z hz => (List.mem_append.mp hz).elim (dst.2.1 z) (src.2.1 z),
            by simpa using lengthOk⟩
        obtain ⟨updated, _⟩ := hR.write (o' := .vec e r (xs ++ ys) s n) hc slot
          ⟨rfl, rfl, rfl, rfl⟩ (by intro eq; cases eq) valid (Frame.set_self ..) separated
        exact ⟨_, _, rfl, SVal.obj k, st.write k _, rfl, updated, SObj.enc_of_live (St.write_get_self slot) (by intro eq; cases eq), next⟩
      · exact run.elim
    | vecvec e r rs xs s n =>
      intro run slot _ dst
      dsimp only at run
      split at run
      · rename_i q qs ys sourceFound
        obtain ⟨rfl, src⟩ := rows_inv hR srcArg sourceFound
        obtain ⟨bound, effects⟩ := run
        obtain ⟨apart, next⟩ := aliasOut_run _ k 0 st.objs _ K effects
        change SymOk c st env K (Prim.vecAppend limit delta [.ref r, .ref q] h)
        simp only [Prim.vecAppend, dst.1, src.1, List.length_map, dst.2.1, src.2.1, ite_eq_left bound, ← List.map_append]
        have separated : ∀ j oj, j ≠ k → st.objs[j]? = some oj → r ∉ oj.reach := fun j oj diff hj =>
          apart_of_alias hR hj slot (by intro eq; cases eq) (by simpa only [obj] using apart j oj hj (by lia))
        let out := SObj.vecvec e r (rs ++ qs) (xs ++ ys) (reStamp s) (st.time-1)
        obtain ⟨stamped, time, fresh, earlier, later⟩ := vv_new_ok hR slot out rfl rfl rfl
        obtain ⟨updated, _⟩ := hR.write2 (o' := out) hc slot rfl (by simp [out])
          (append_outer dst src (append_length dst.2.2.1 bound)) (Frame.set_self ..) stamped time fresh earlier later separated
        exact ⟨_, _, rfl, SVal.obj k, st.write k _, rfl, updated, SObj.enc_of_live (St.write_get_self slot) (by simp [out]), next⟩
      · exact run.elim
  · exact run.elim

theorem symVecConcat_sound (hc : c.Ok) (hR : St.Rep c st env h)
    {vs ws} (args : SVal.Encs st.objs vs ws) (run : (symVecConcat vs st).run K) :
    SymOk c st env K (Prim.vecConcat ws h) := by
  unfold symVecConcat at run
  split at run
  · rename_i k source
    obtain ⟨_, _, rfl, leftArg, rightArg⟩ := Encs.two args
    obtain ⟨_, _, rfl, left⟩ := obj_inv hR leftArg
    revert run left
    cases obj : st.obj k with
    | none | cell => intro run; exact run.elim
    | vec e r xs s n =>
      intro run left
      dsimp only at run
      split at run
      · rename_i q ys found
        obtain ⟨rfl, right⟩ := inner_inv hR rightArg found
        obtain ⟨size, next⟩ := run
        change SymOk c st env K (Prim.vecConcat [.ref r, .ref q] h)
        simp only [Prim.vecConcat, left.1, right.1, List.length_map, ite_eq_left size.2, ← List.map_append]
        let out := SObj.vec e h.length (xs ++ ys) (.alloc st.time) st.time
        have holds : out.Holds (h ++ [.vec ((xs ++ ys).map (Ty.enc e)) e]) :=
          ⟨by simp, fun z hz => (List.mem_append.mp hz).elim (left.2.1 z) (right.2.1 z), by simpa using size⟩
        obtain ⟨rep, _⟩ := hR.alloc (o := out) hc _ rfl rfl rfl holds
        refine ⟨_, _, rfl, .obj (len st.objs), st.push out, rfl, rep, ?_, next h.length⟩
        rw [len]
        exact SObj.enc_of_live (get_snoc_len st.objs out) (by simp [out])
      · exact run.elim
    | vecvec e r rs xs s n =>
      intro run left
      dsimp only at run
      split at run
      · rename_i q qs ys found
        obtain ⟨rfl, right⟩ := rows_inv hR rightArg found
        obtain ⟨size, next⟩ := run
        change SymOk c st env K (Prim.vecConcat [.ref r, .ref q] h)
        simp only [Prim.vecConcat, left.1, right.1, List.length_map, left.2.1, right.2.1, ite_eq_left size.2, ← List.map_append]
        let out := SObj.vecvec e h.length (rs ++ qs) (xs ++ ys) (.alloc st.time) st.time
        have holds : out.Holds (h ++ [.vec ((rs ++ qs).map Value.ref) (.vectorRef e)]) :=
          ⟨by simp, by simp [left.2.1, right.2.1], by simpa using size,
            fun j hj => (concat_row left right j hj).append _⟩
        obtain ⟨rep, _⟩ := hR.alloc (o := out) hc _ rfl rfl rfl holds
        refine ⟨_, _, rfl, .obj (len st.objs), st.push out, rfl, rep, ?_, next h.length⟩
        rw [len]
        exact SObj.enc_of_live (get_snoc_len st.objs out) (by simp [out])
      · exact run.elim
  · exact run.elim

end Vjl.Logic
