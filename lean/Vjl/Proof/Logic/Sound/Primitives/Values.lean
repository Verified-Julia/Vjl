/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.Arithmetic

namespace Vjl.Logic

variable {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop} {vs : List SVal}
  {ws : List Value}

theorem symToInt_sound (t : IntTy) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symToInt t vs st).run K) : SymOk c st env K (Prim.toInt t ws h) := by
  unfold symToInt at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv ha
    simp only [Prim.toInt, ite_eq_left H.1]
    exact SymOk.pure hR (.int H.1) H.2
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    rw [Enc.big_inv ha]
    simp only [Prim.toInt, ite_eq_left H.1]
    exact SymOk.pure hR (.int H.1) H.2
  · exact H.elim

theorem symToBig_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symToBig vs st).run K) : SymOk c st env K (Prim.toBig ws h) := by
  unfold symToBig at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv ha
    exact SymOk.pure hR .big H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    rw [Enc.big_inv ha]
    exact SymOk.pure hR .big H
  · exact H.elim

theorem symBigUnary_sound (op : Int → Int) (P : Prim)
    (hP : ∀ a h, P [.big a] h = some (.big (op a), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symBigUnary op vs st).run K) : SymOk c st env K (P ws h) := by
  unfold symBigUnary at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    rw [Enc.big_inv ha, hP]
    exact SymOk.pure hR .big H
  · exact H.elim

theorem symBigPow_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symBigPow vs st).run K) : SymOk c st env K (Prim.bigPow ws h) := by
  unfold symBigPow at H
  split at H
  · obtain ⟨wa, wn, rfl, ha, hn⟩ := Encs.two hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv hn
    rw [Enc.big_inv ha]
    simp only [Prim.bigPow, ite_eq_left H.1]
    exact SymOk.pure hR .big H.2
  · exact H.elim

theorem symNot_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symNot vs st).run K) : SymOk c st env K (Prim.not ws h) := by
  unfold symNot at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨b, rfl, hb⟩ := Enc.prop_inv ha
    refine SymOk.pure hR (.prop ?_) H
    rw [← hb]; cases b <;> simp
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    rw [Enc.lit_inv ha]
    refine SymOk.pure hR ?_ H
    rename_i b
    cases b <;> exact .lit
  · exact H.elim

theorem symAnd_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symAnd vs st).run K) : SymOk c st env K (Prim.and ws h) := by
  unfold symAnd at H
  split at H
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨a, rfl, pa⟩ := Enc.prop_inv ha
    obtain ⟨b, rfl, pb⟩ := Enc.prop_inv hb
    refine SymOk.pure hR (.prop ?_) H
    rw [← pa, ← pb]; cases a <;> cases b <;> simp
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    rw [Enc.lit_inv ha, Enc.lit_inv hb]
    refine SymOk.pure hR ?_ H
    rename_i a b
    cases a <;> cases b <;> exact .lit
  · exact H.elim

theorem symOr_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symOr vs st).run K) : SymOk c st env K (Prim.or ws h) := by
  unfold symOr at H
  split at H
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨a, rfl, pa⟩ := Enc.prop_inv ha
    obtain ⟨b, rfl, pb⟩ := Enc.prop_inv hb
    refine SymOk.pure hR (.prop ?_) H
    rw [← pa, ← pb]; cases a <;> cases b <;> simp
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    rw [Enc.lit_inv ha, Enc.lit_inv hb]
    refine SymOk.pure hR ?_ H
    rename_i a b
    cases a <;> cases b <;> exact .lit
  · exact H.elim

theorem symGuardDiv_sound (t : IntTy) (op : Int → Int → Int) (P : Prim)
    (hP : ∀ s₁ s₂ a b h, P [.int s₁ a, .int s₂ b] h =
      some (.bool (decide (b ≠ 0 ∧ t.InRange (op a b))), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symGuardDiv t op vs st).run K) :
    SymOk c st env K (P ws h) := by
  unfold symGuardDiv at H
  split at H
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv ha
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    rw [hP]
    exact SymOk.pure hR Enc.bool_of H
  · exact H.elim

theorem symGuardNonzero_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symGuardNonzero vs st).run K) : SymOk c st env K (Prim.guardNonzero ws h) := by
  unfold symGuardNonzero at H
  split at H
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    exact SymOk.pure hR Enc.bool_of H
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    rw [Enc.big_inv hb]
    exact SymOk.pure hR Enc.bool_of H
  · exact H.elim

theorem symGuardToInt_sound (t : IntTy) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symGuardToInt t vs st).run K) : SymOk c st env K (Prim.guardToInt t ws h) := by
  unfold symGuardToInt at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv ha
    exact SymOk.pure hR Enc.bool_of H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    rw [Enc.big_inv ha]
    exact SymOk.pure hR Enc.bool_of H
  · exact H.elim

theorem Encs.get {objs : List SObj} : ∀ {vs : List SVal} {ws : List Value} {n : Nat} {v : SVal},
    SVal.Encs objs vs ws → vs[n]? = some v → ∃ w, ws[n]? = some w ∧ SVal.Enc objs v w
  | [], _, _, _, _, H => by simp at H
  | _ :: _, _, 0, _, .cons hv _, H => by
    simp at H; subst H; exact ⟨_, rfl, hv⟩
  | _ :: _, _, n + 1, _, .cons _ hvs, H => by
    simp only [List.getElem?_cons_succ] at H ⊢
    exact Encs.get hvs H

theorem symStructOfTuple_sound (tag : Nat) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symStructOfTuple tag vs st).run K) : SymOk c st env K (Prim.structOfTuple tag ws h) := by
  unfold symStructOfTuple at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨fs, rfl, hfs⟩ := Enc.tuple_inv ha
    exact SymOk.pure hR (.struct hfs) H
  · exact H.elim

theorem symField_sound (i : Nat) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symField i vs st).run K) : SymOk c st env K (Prim.field i ws h) := by
  unfold symField at H
  split at H
  · split at H
    · rename_i us v e
      obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
      obtain ⟨us', rfl, hus⟩ := Enc.tuple_inv ha
      rw [get?] at e
      obtain ⟨w, hw, he⟩ := Encs.get hus e
      simp only [Prim.field, hw]
      exact SymOk.pure hR he H
    · exact H.elim
  · split at H
    · rename_i g us v e
      obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
      obtain ⟨us', rfl, hus⟩ := Enc.struct_inv ha
      rw [get?] at e
      obtain ⟨w, hw, he⟩ := Encs.get hus e
      simp only [Prim.field, hw]
      exact SymOk.pure hR he H
    · exact H.elim
  · exact H.elim

theorem known_ne_undef {objs : List SObj} {v : SVal} {w : Value} (hv : SVal.Enc objs v w)
    (hk : SVal.known v = true) : w ≠ .sym 0 := by
  cases hv with
  | sym => intro e; cases e; revert hk; decide
  | @raw w =>
    intro e
    subst e
    revert hk
    decide
  | @val t x _ => exact Ty.enc_solid t x (by simpa [SVal.known] using hk)
  | _ => intro e; cases e

theorem definedField_some {h : Heap} {g i : Nat} {ws : List Value} {w : Value}
    (hw : ws[i - 1]? = some w) (hne : w ≠ .sym 0) :
    Prim.definedField i [.struct g ws] h = some (w, h) := by
  simp only [Prim.definedField, hw]
  first
  | done
  | cases w with
    | sym g =>
      cases g with
      | zero => exact absurd rfl hne
      | succ g => rfl
    | _ => rfl

theorem symDefinedField_sound (i : Nat) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symDefinedField i vs st).run K) : SymOk c st env K (Prim.definedField i ws h) := by
  unfold symDefinedField at H
  split at H
  · split at H
    · rename_i us v e
      obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
      obtain ⟨us', rfl, hus⟩ := Enc.struct_inv ha
      rw [get?] at e
      obtain ⟨w, hw, he⟩ := Encs.get hus e
      split at H
      · rename_i hk
        rw [definedField_some hw (known_ne_undef he hk)]
        exact SymOk.pure hR he H
      · exact H.elim
    · exact H.elim
  · exact H.elim

theorem symIter_sound (i : Nat) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symIter i vs st).run K) : SymOk c st env K (Prim.indexedIterate i ws h) := by
  unfold symIter at H
  split at H
  · split at H
    · rename_i us v e
      obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
      obtain ⟨us', rfl, hus⟩ := Enc.tuple_inv ha
      rw [get?] at e
      obtain ⟨w, hw, he⟩ := Encs.get hus e
      simp only [Prim.indexedIterate, hw]
      exact SymOk.pure hR (.tuple (.cons he (.cons (.int H.1) .nil))) H.2
    · exact H.elim
  · exact H.elim

theorem symId_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symId vs st).run K) : SymOk c st env K (Prim.id ws h) := by
  unfold symId at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    exact SymOk.pure hR ha H
  · exact H.elim

theorem symUnitRange_sound (t : IntTy) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symUnitRange t vs st).run K) : SymOk c st env K (Prim.unitRange t ws h) := by
  unfold symUnitRange at H
  split at H
  · rename_i s₁ a s₂ b hs
    obtain ⟨e1, e2⟩ := sameTy_two hs
    subst s₁ s₂
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨rfl, ia⟩ := Enc.int_inv ha
    obtain ⟨rfl, ib⟩ := Enc.int_inv hb
    have e : (if a ≤ b then b else t.wrap (a - 1)) = Max.max b (a - 1) := by
      by_cases hab : a ≤ b
      · rw [ite_eq_left hab]; lia
      · rw [ite_eq_right hab, IntTy.wrap_eq_self (by unfold IntTy.InRange at ia ib ⊢; lia)]; lia
    simp only [Prim.unitRange, e]
    refine SymOk.pure hR (.struct (.cons (.int ia) (.cons (.int ?_) .nil))) H
    unfold IntTy.InRange at ia ib ⊢; lia
  · exact H.elim

theorem Enc.pair_int_inv {objs : List SObj} {g : Nat} {a b : SVal} {w : Value}
    (H : SVal.Enc objs (.struct g [a, b]) w) :
    ∃ wa wb, w = .struct g [wa, wb] ∧ SVal.Enc objs a wa ∧ SVal.Enc objs b wb := by
  obtain ⟨us, rfl, hus⟩ := Enc.struct_inv H
  obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hus
  exact ⟨wa, wb, rfl, ha, hb⟩

theorem symRangeFirst_sound (t : IntTy) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symRangeFirst t vs st).run K) : SymOk c st env K (Prim.rangeFirst t ws h) := by
  unfold symRangeFirst at H
  split at H
  · rename_i g s a s' b
    split at H
    · rename_i hs
      cases IntTy.eq_of_beqL hs
      obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
      obtain ⟨wa, wb, rfl, ha, hb⟩ := Enc.pair_int_inv ha
      obtain ⟨rfl, ia⟩ := Enc.int_inv ha
      obtain ⟨rfl, -⟩ := Enc.int_inv hb
      simp only [Prim.rangeFirst]
      by_cases hba : b < a
      · rw [ite_eq_left hba]; exact SymOk.pure hR .nothing (H.1 hba)
      · rw [ite_eq_right hba]
        exact SymOk.pure hR (.tuple (.cons (.int ia) (.cons (.int ia) .nil))) (H.2 hba)
    · exact H.elim
  · exact H.elim

theorem symRangeNext_sound (t : IntTy) (P : Prim) (b i : Int)
    (hP : ∀ h, P ws h = some (if i = b then .nothing
      else .tuple [.int t (t.wrap (i + 1)), .int t (t.wrap (i + 1))], h))
    (hR : St.Rep c st env h) (H : (symRangeNext t b i st).run K) : SymOk c st env K (P ws h) := by
  rw [hP]
  by_cases hib : i = b
  · rw [ite_eq_left hib]; exact SymOk.pure hR .nothing (H.1 hib)
  · rw [ite_eq_right hib]
    obtain ⟨hr, hK⟩ := H.2 hib
    rw [IntTy.wrap_eq_self hr]
    exact SymOk.pure hR (.tuple (.cons (.int hr) (.cons (.int hr) .nil))) hK

theorem symRangeNextA_sound (t : IntTy) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symRangeNextA t vs st).run K) : SymOk c st env K (Prim.rangeNext t ws h) := by
  unfold symRangeNextA at H
  split at H
  · rename_i g u s b s' i
    obtain ⟨wr, wi, rfl, hr, hi⟩ := Encs.two hvs
    obtain ⟨wa, wb, rfl, -, hb⟩ := Enc.pair_int_inv hr
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    obtain ⟨rfl, -⟩ := Enc.int_inv hi
    exact symRangeNext_sound t _ b i (fun _ => rfl) hR H
  · exact H.elim

theorem symOneTo_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symOneTo vs st).run K) : SymOk c st env K (Prim.oneTo ws h) := by
  unfold symOneTo at H
  split at H
  · rename_i n
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨rfl, ia⟩ := Enc.int_inv ha
    have e : (if 0 ≤ n then n else 0) = Max.max n 0 := by
      by_cases hn : 0 ≤ n
      · rw [ite_eq_left hn]; lia
      · rw [ite_eq_right hn]; lia
    simp only [Prim.oneTo, e]
    refine SymOk.pure hR (.struct (.cons (.int ?_) .nil)) H
    unfold IntTy.InRange at ia ⊢; simp [IntTy.min, IntTy.max, IntTy.bits, IntTy.signed] at ia ⊢; lia
  · exact H.elim

theorem Enc.one_int_inv {objs : List SObj} {g : Nat} {a : SVal} {w : Value}
    (H : SVal.Enc objs (.struct g [a]) w) : ∃ wa, w = .struct g [wa] ∧ SVal.Enc objs a wa := by
  obtain ⟨us, rfl, hus⟩ := Enc.struct_inv H
  obtain ⟨wa, rfl, ha⟩ := Encs.one hus
  exact ⟨wa, rfl, ha⟩

theorem symOneToFirst_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symOneToFirst vs st).run K) : SymOk c st env K (Prim.oneToFirst ws h) := by
  unfold symOneToFirst at H
  split at H
  · rename_i g s b
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨wb, rfl, hb⟩ := Enc.one_int_inv ha
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    simp only [Prim.oneToFirst]
    by_cases hb1 : b < 1
    · rw [ite_eq_left hb1]; exact SymOk.pure hR .nothing (H.1 hb1)
    · rw [ite_eq_right hb1]
      have i1 : IntTy.i64.InRange 1 := by decide
      exact SymOk.pure hR (.tuple (.cons (.int i1) (.cons (.int i1) .nil))) (H.2 hb1)
  · exact H.elim

theorem symOneToNext_sound (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symOneToNext vs st).run K) : SymOk c st env K (Prim.oneToNext ws h) := by
  unfold symOneToNext at H
  split at H
  · rename_i g s b s' i
    obtain ⟨wr, wi, rfl, hr, hi⟩ := Encs.two hvs
    obtain ⟨wb, rfl, hb⟩ := Enc.one_int_inv hr
    obtain ⟨rfl, -⟩ := Enc.int_inv hb
    obtain ⟨rfl, -⟩ := Enc.int_inv hi
    exact symRangeNext_sound .i64 _ b i (fun _ => rfl) hR H
  · exact H.elim

end Vjl.Logic
