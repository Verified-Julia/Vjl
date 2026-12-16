/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Calls
import Vjl.Proof.Logic.Sound.Primitives.Float64
import Vjl.Proof.Logic.Sound.Primitives.Dictionaries
import Vjl.Proof.Logic.Sound.Primitives.VectorGrowth
import Vjl.Proof.Logic.Sound.Primitives.Queries

namespace Vjl.Logic

theorem symExt_sound {ext : List External} {libs : List TSpec} (hL : ExtsOk libs ext) {c : RCtx} {st : St}
    {env : Env} {h : Heap} {K : SVal → St → Prop} {vs : List SVal} {ws : List Value} (k : Nat)
    (hc : c.Ok) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symExt libs k vs st).run K) : SymOk c st env K ((PrimTag.ext k).impl ext ws h) := by
  unfold symExt at H
  split at H
  · rename_i sg hsg
    rw [get?] at hsg
    split at H
    · rename_i hg hn
      have hfull : sg.sig.full ws = ws := by simp [Sig.full, hg, hn]
      obtain ⟨hpre, -, hpost⟩ := specOutSound c sg (fun _ o => o) (fun _ => True) vs ws st env h K
        (fun _ _ _ H => ⟨trivial, H⟩) hc hR hvs H
      have hpre' : sg.rawSpec.pre (sg.sig.full ws) h := by rw [hfull]; exact hpre
      obtain ⟨w, h', e, hp⟩ := hL k sg hsg ws h hpre'
      have hp' : sg.rawSpec.post (sg.sig.full ws) h w h' := hp
      rw [hfull] at hp'
      refine ⟨w, h', ?_, hpost w h' hp'⟩
      change (ext.getD k (fun _ _ => .unsupported) ws h).success? = some (w, h')
      rw [e]
      rfl
    · exact H.elim
  · exact H.elim

theorem min_ite (a b : Int) : (if b < a then b else a) = Min.min a b := by
  rw [Int.min_def]; split <;> split <;> lia

theorem max_ite (a b : Int) : (if a < b then b else a) = Max.max a b := by
  rw [Int.max_def]; split <;> split <;> lia

theorem bigOp_cases {P : Prim} {op : Int → Int → Int}
    (h1 : ∀ s a b h, P [.int s a, .big b] h = some (.big (op a b), h))
    (h2 : ∀ s a b h, P [.big a, .int s b] h = some (.big (op a b), h))
    (h3 : ∀ a b h, P [.big a, .big b] h = some (.big (op a b), h)) :
    ∀ ws a b h, bigArgsV ws = some (a, b) → P ws h = some (.big (op a b), h) := by
  intro ws a b h H
  rcases bigArgsV_cases H with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl
  · exact h1 ..
  · exact h2 ..
  · exact h3 ..

theorem bigDiv_cases {P : Prim} {op : Int → Int → Int}
    (h1 : ∀ s a b h, b ≠ 0 → P [.int s a, .big b] h = some (.big (op a b), h))
    (h2 : ∀ s a b h, b ≠ 0 → P [.big a, .int s b] h = some (.big (op a b), h))
    (h3 : ∀ a b h, b ≠ 0 → P [.big a, .big b] h = some (.big (op a b), h)) :
    ∀ ws a b h, bigArgsV ws = some (a, b) → b ≠ 0 → P ws h = some (.big (op a b), h) := by
  intro ws a b h H hb
  rcases bigArgsV_cases H with ⟨s, rfl⟩ | ⟨s, rfl⟩ | rfl
  · exact h1 _ _ _ _ hb
  · exact h2 _ _ _ _ hb
  · exact h3 _ _ _ hb

theorem minmax_inRange {t : IntTy} {a b : Int} (ha : t.InRange a) (hb : t.InRange b) :
    t.InRange (Min.min a b) ∧ t.InRange (Max.max a b) := by
  unfold IntTy.InRange at *
  rw [Int.min_def, Int.max_def]
  constructor <;> split <;> lia

theorem symBase_sound {ext : List External} {libs : List TSpec} (hL : ExtsOk libs ext) {c : RCtx}
    {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop} {vs : List SVal} {ws : List Value}
    (p : PrimTag) (hc : c.Ok) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (p.symBase libs vs st).run K) : SymOk c st env K (p.impl ext ws h) := by
  cases p with
  | id => exact symId_sound hR hvs H
  | dict op k v => exact symDict_sound op k v hR hvs H
  | add t => exact symArith_sound t _ _ (fun _ _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.add]) hR hvs H
  | floatAdd | floatSub | floatMul | floatDiv =>
    exact symFloat2_sound hvs H fun _ _ result => SymOk.pure hR .raw result
  | floatNeg | floatAbs =>
    exact symFloat1_sound hvs H fun _ result => SymOk.pure hR .raw result
  | floatLt | floatLe | floatEq | floatIsEqual =>
    exact symFloat2_sound hvs H fun _ _ result => SymOk.pure hR (.prop Iff.rfl) result
  | floatNe =>
    exact symFloat2_sound hvs H fun _ _ result => SymOk.pure hR (.prop (by simp)) result
  | floatIsNaN | floatIsFinite =>
    exact symFloat1_sound hvs H fun _ result => SymOk.pure hR (.prop Iff.rfl) result
  | guardSqrt =>
    exact symFloat1_sound hvs H fun _ result => SymOk.pure hR (.prop (by simp)) result
  | floatSqrt =>
    apply symFloat1_sound hvs H
    intro a result
    change SymOk _ _ _ _ (if a.less (.zero false) then none else some (.float a.sqrt, h))
    rw [show a.less (.zero false) = false from result.1]
    exact SymOk.pure hR .raw result.2
  | floatOfInt | floatFromBits => exact symIntToFloat_sound _ hR hvs H
  | floatDecompose =>
    apply symFloat1_sound hvs H
    intro a result
    obtain ⟨hm, he, hs⟩ := decompose_ranges a
    exact SymOk.pure hR (.tuple (.cons (.int hm) (.cons (.int he) (.cons (.int hs) .nil)))) result
  | sub t => exact symArith_sound t _ _ (fun _ _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.sub]) hR hvs H
  | mul t => exact symArith_sound t _ _ (fun _ _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.mul]) hR hvs H
  | neg t => exact symUnary_sound t _ _ (fun _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.neg]) hR hvs H
  | abs t => exact symUnary_sound t _ _ (fun _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.abs]) hR hvs H
  | div t => exact symDivLike_sound t _ _ (fun _ _ _ hb => by simp [PrimTag.impl, Prim.fixed, Prim.div, hb]) hR hvs H
  | fld t => exact symDivLike_sound t _ _ (fun _ _ _ hb => by simp [PrimTag.impl, Prim.fixed, Prim.fld, hb]) hR hvs H
  | rem t =>
    exact symRemLike_sound t _ _ (fun _ _ _ hb => by simp [PrimTag.impl, Prim.fixed, Prim.rem, hb])
      (fun _ _ ha hb h0 => tmod_inRange ha hb h0) hR hvs H
  | mod t =>
    exact symRemLike_sound t _ _ (fun _ _ _ hb => by simp [PrimTag.impl, Prim.fixed, Prim.mod, hb])
      (fun _ _ _ hb h0 => fmod_inRange hb h0) hR hvs H
  | min t =>
    exact symExact_sound t _ _ (fun a b _ => by simp [PrimTag.impl, Prim.fixed, Prim.min, min_ite])
      (fun _ _ ha hb => (minmax_inRange ha hb).1) hR hvs H
  | max t =>
    exact symExact_sound t _ _ (fun a b _ => by simp [PrimTag.impl, Prim.fixed, Prim.max, max_ite])
      (fun _ _ ha hb => (minmax_inRange ha hb).2) hR hvs H
  | wrapTo t => exact symWrap_sound t hR hvs H
  | bit2 o t => exact symBit2_sound o t hR hvs H
  | bit1 o t => exact symBit1_sound o t hR hvs H
  | toInt t => exact symToInt_sound t hR hvs H
  | toBig => exact symToBig_sound hR hvs H
  | lt =>
    exact symCmp_sound _ _ (cmp_cases (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)) hR hvs H
  | le =>
    exact symCmp_sound _ _ (cmp_cases (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)) hR hvs H
  | eq =>
    exact symCmp_sound _ _ (cmp_cases (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)) hR hvs H
  | ne =>
    exact symCmp_sound _ _ (cmp_cases (fun _ _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ _ => rfl) (fun _ _ _ => rfl)) hR hvs H
  | swap _ => exact H.elim
  | bigAdd =>
    exact symBig_sound _ _ (bigOp_cases (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl)) hR hvs H
  | bigSub =>
    exact symBig_sound _ _ (bigOp_cases (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl)) hR hvs H
  | bigMul =>
    exact symBig_sound _ _ (bigOp_cases (fun _ _ _ _ => rfl) (fun _ _ _ _ => rfl)
      (fun _ _ _ => rfl)) hR hvs H
  | bigNeg | bigAbs => exact symBigUnary_sound _ _ (fun _ _ => rfl) hR hvs H
  | bigPow => exact symBigPow_sound hR hvs H
  | bigDiv =>
    exact symBigDiv_sound _ _ (bigDiv_cases (fun _ _ _ _ hb => ite_eq_left hb)
      (fun _ _ _ _ hb => ite_eq_left hb) (fun _ _ _ hb => ite_eq_left hb)) hR hvs H
  | bigRem =>
    exact symBigDiv_sound _ _ (bigDiv_cases (fun _ _ _ _ hb => ite_eq_left hb)
      (fun _ _ _ _ hb => ite_eq_left hb) (fun _ _ _ hb => ite_eq_left hb)) hR hvs H
  | bigFld =>
    exact symBigDiv_sound _ _ (bigDiv_cases (fun _ _ _ _ hb => ite_eq_left hb)
      (fun _ _ _ _ hb => ite_eq_left hb) (fun _ _ _ hb => ite_eq_left hb)) hR hvs H
  | bigMod =>
    exact symBigDiv_sound _ _ (bigDiv_cases (fun _ _ _ _ hb => ite_eq_left hb)
      (fun _ _ _ _ hb => ite_eq_left hb) (fun _ _ _ hb => ite_eq_left hb)) hR hvs H
  | not => exact symNot_sound hR hvs H
  | and => exact symAnd_sound hR hvs H
  | or => exact symOr_sound hR hvs H
  | egal => exact symEgal_sound hR hvs H
  | guardDiv t => exact symGuardDiv_sound t _ _ (fun _ _ _ _ _ => rfl) hR hvs H
  | guardFld t => exact symGuardDiv_sound t _ _ (fun _ _ _ _ _ => rfl) hR hvs H
  | guardNonzero => exact symGuardNonzero_sound hR hvs H
  | guardToInt t => exact symGuardToInt_sound t hR hvs H
  | guardIndex => exact symGuardIndex_sound hR hvs H
  | guardNonempty =>
    exact symVecLen_sound (fun n => .prop .bounds (n ≠ 0)) (fun n => .bool (n != 0)) _
      (fun r es _ h hr => by simp only [PrimTag.impl, Prim.guardNonempty, hr])
      (fun n _ => .prop (by simp)) hR hvs H
  | tuple => exact SymOk.pure hR (.tuple hvs) H
  | field i =>
    cases i with
    | zero => exact H.elim
    | succ i => exact symField_sound (i + 1) hR hvs H
  | definedField i =>
    cases i with
    | zero => exact H.elim
    | succ i => exact symDefinedField_sound (i + 1) hR hvs H
  | struct tag => exact SymOk.pure hR (.struct hvs) H
  | structOfTuple tag => exact symStructOfTuple_sound tag hR hvs H
  | indexedIterate i =>
    cases i with
    | zero => exact H.elim
    | succ i => exact symIter_sound (i + 1) hR hvs H
  | unitRange t => exact symUnitRange_sound t hR hvs H
  | rangeFirst t => exact symRangeFirst_sound t hR hvs H
  | rangeNext t => exact symRangeNextA_sound t hR hvs H
  | oneTo => exact symOneTo_sound hR hvs H
  | oneToFirst => exact symOneToFirst_sound hR hvs H
  | oneToNext => exact symOneToNext_sound hR hvs H
  | vecEmpty e => exact symVecEmpty_sound e hc hR hvs H
  | vecEmptyVV e => exact symVecEmptyVV_sound e hc hR hvs H
  | vecLength =>
    exact symVecLen_sound _ (fun n => .int .i64 (n : Int)) _
      (fun r es _ h hr => by simp only [PrimTag.impl, Prim.vecLength, hr])
      (fun n hn => .int hn) hR hvs H
  | vecIsEmpty =>
    exact symVecLen_sound (fun n => .prop .cond (n = 0)) (fun n => .bool (n == 0)) _
      (fun r es _ h hr => by simp only [PrimTag.impl, Prim.vecIsEmpty, hr])
      (fun n _ => .prop (by simp)) hR hvs H
  | vecGet => exact symVecGet_sound hc hR hvs H
  | vecIter => exact symVecIter_sound hc hR hvs H
  | vecSet => exact symVecSet_sound hc hR hvs H
  | vecSort t => exact symVecSort_sound t hc hR hvs H
  | vecPush limit => exact symVecPush_sound limit hc hR hvs H
  | vecAppend limit delta => exact symVecAppend_sound limit delta hc hR hvs H
  | vecConcat => exact symVecConcat_sound hc hR hvs H
  | vecCopy => exact symVecCopy_sound hc hR hvs H
  | vecSlice => exact symVecSlice_sound hc hR hvs H
  | vecOf e => exact symVecOf_sound e hc hR hvs H
  | vecFill e => exact symVecFill_sound e hc hR hvs H
  | vecJunk k => exact symVecJunk_sound k hc hR hvs H
  | vecPop => exact symVecPop_sound hc hR hvs H
  | newMut tag => exact symNewMut_sound tag hc hR hvs H
  | newMutJunk tag omitted => exact symNewMutJunk_sound tag omitted hc hR hvs H
  | newMutOfTuple tag => exact symNewMutT_sound tag hc hR hvs H
  | getMut i =>
    cases i with
    | zero => exact H.elim
    | succ i => exact symGetMut_sound (i + 1) hR hvs H
  | setMut i =>
    cases i with
    | zero => exact H.elim
    | succ i => exact symSetMut_sound (i + 1) hc hR hvs H
  | isAssigned i =>
    cases i with
    | zero => exact H.elim
    | succ i => exact symIsAssigned_sound (i + 1) hR hvs H
  | isa t => exact symIsa_sound t hR hvs H
  | assertType t => exact symAssert_sound t hR hvs H
  | ext k => exact symExt_sound hL k hc hR hvs H
  | strEq => exact symStrEq_sound hR hvs H
  | boolEq => exact symBoolEq_sound hR hvs H
  | bigShl =>
    exact symBigShift_sound (fun a k => a * 2 ^ k) Prim.bigShl (fun _ _ _ _ hn => by simp [Prim.bigShl, hn]) hR hvs H
  | bigShr =>
    exact symBigShift_sound (fun a k => a / 2 ^ k) Prim.bigShr (fun _ _ _ _ hn => by simp [Prim.bigShr, hn]) hR hvs H
  | rangeLength => exact symRangeLength_sound hR hvs H
  | strConcat => exact symStrConcat_sound hR hvs H
  | strLength => exact symStrLength_sound hR hvs H
  | vecSize =>
    exact symVecLen_sound _ (fun n => .tuple [.int .i64 (n : Int)]) _
      (fun r es _ h hr => by simp only [PrimTag.impl, Prim.vecSize, hr])
      (fun n hn => .tuple (.cons (.int hn) .nil)) hR hvs H
  | vecIndices =>
    exact symVecLen_sound _ (fun n => .struct Tag.oneTo [.int .i64 (n : Int)]) _
      (fun r es _ h hr => by simp only [PrimTag.impl, Prim.vecIndices, hr])
      (fun n hn => .struct (.cons (.int hn) .nil)) hR hvs H
  | vecFirst => exact symVecFirst_sound hc hR hvs H
  | vecLast => exact symVecLast_sound hc hR hvs H
  | vecReverse => exact symVecReverse_sound hc hR hvs H
  | vecReverseInPlace => exact symVecReverseInPlace_sound hc hR hvs H
  | vecClear => exact symVecClear_sound hc hR hvs H
  | vecSum t => exact symVecSum_sound t hR hvs H
  | vecBigSum => exact symVecBigSum_sound hR hvs H
  | vecMaximum t =>
    exact symVecExtreme_sound _ _ t _ (Prim.vecMaximum t)
      (fun r es _ h x rest hr hint => by simp only [Prim.vecMaximum, hr, hint]) foldl_maximum hR hvs H
  | vecMinimum t =>
    exact symVecExtreme_sound _ _ t _ (Prim.vecMinimum t)
      (fun r es _ h x rest hr hint => by simp only [Prim.vecMinimum, hr, hint]) foldl_minimum hR hvs H
  | vecContains => exact symVecContains_sound hR hvs H
  | vecEq => exact symVecEq_sound hR hvs H
  | _ => exact H.elim

theorem symSound0 {ext : List External} {libs : List TSpec} (hL : ExtsOk libs ext) {c : RCtx} (p : PrimTag)
    {vs : List SVal} {ws : List Value} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop}
    (hc : c.Ok) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (p.sym libs vs st).run K) :
    SymOk c st env K (p.impl ext ws h) := by
  cases p with
  | swap q =>
    have e : PrimTag.sym libs (.swap q) vs st = (match swapArgs vs with
        | some ws => q.symBase libs ws st
        | none => .stuck) := rfl
    rw [e] at H
    cases hsw : swapArgs vs with
    | none => rw [hsw] at H; exact (H : False).elim
    | some us =>
      rw [hsw] at H
      unfold swapArgs at hsw
      split at hsw
      · rename_i a b
        cases hsw
        obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
        exact symBase_sound hL q hc hR (.cons hb (.cons ha .nil)) H
      · cases hsw
  | checked _ _ q => exact symBase_sound hL q hc hR hvs H
  | _ => exact symBase_sound hL _ hc hR hvs H

theorem symSound : SymSound := by
  intro ext libs hL wrap c p vs ws st env h K hc hR hvs H
  cases wrap with
  | false => exact symSound0 hL p hc hR hvs H
  | true =>
    cases p with
    | add t => exact symWrapArith_sound t _ _ (fun _ _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.add]) hR hvs H
    | sub t => exact symWrapArith_sound t _ _ (fun _ _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.sub]) hR hvs H
    | mul t => exact symWrapArith_sound t _ _ (fun _ _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.mul]) hR hvs H
    | neg t => exact symWrapUnary_sound t _ _ (fun _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.neg]) hR hvs H
    | abs t => exact symWrapUnary_sound t _ _ (fun _ _ => by simp [PrimTag.impl, Prim.fixed, Prim.abs]) hR hvs H
    | _ => exact symSound0 hL _ hc hR hvs H

end Vjl.Logic
