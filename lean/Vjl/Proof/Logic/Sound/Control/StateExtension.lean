/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Control.Registers

namespace Vjl.Logic

namespace SS

def Out.All (P : St → Prop) : Out → Prop
  | .ok _ st => P st
  | .obl _ _ _ o => Out.All P o
  | .hyp _ o => Out.All P o
  | .both a b => Out.All P a ∧ Out.All P b
  | .all _ _ o => ∀ x, Out.All P (o x)
  | .ref _ o => ∀ x, Out.All P (o x)
  | .refs _ o => ∀ x, Out.All P (o x)
  | .stuck => True
  | .fail _ => True

theorem Out.run_all {P : St → Prop} : ∀ {o : Out} {K : SVal → St → Prop}, o.run K → Out.All P o →
    o.run (fun v st => K v st ∧ P st)
  | .ok _ _, _, h, ha => ⟨h, ha⟩
  | .obl _ _ _ o, _, h, ha => ⟨h.1, Out.run_all (o := o) h.2 ha⟩
  | .hyp _ o, _, h, ha => fun hp => Out.run_all (o := o) (h hp) ha
  | .both a b, _, h, ha => ⟨Out.run_all (o := a) h.1 ha.1, Out.run_all (o := b) h.2 ha.2⟩
  | .all _ _ o, _, h, ha => fun x => Out.run_all (o := o x) (h x) (ha x)
  | .ref _ o, _, h, ha => fun x => Out.run_all (o := o x) (h x) (ha x)
  | .refs _ o, _, h, ha => fun x => Out.run_all (o := o x) (h x) (ha x)
  | .stuck, _, h, _ => h
  | .fail _, _, h, _ => h

theorem Out.run_lab (l : String) (K : SVal → St → Prop) : ∀ o : Out, (o.lab l).run K = o.run K
  | .ok _ _ => rfl
  | .obl _ _ p o => by
    show (Obl _ _ p ∧ (o.lab l).run K) = (Obl _ _ p ∧ o.run K)
    rw [Out.run_lab l K o]
  | .hyp p o => by
    show (p → (o.lab l).run K) = (p → o.run K)
    rw [Out.run_lab l K o]
  | .both a b => by
    show ((a.lab l).run K ∧ (b.lab l).run K) = (a.run K ∧ b.run K)
    rw [Out.run_lab l K a, Out.run_lab l K b]
  | .all _ t o => by
    show (∀ x : t.M, ((o x).lab l).run K) = (∀ x : t.M, (o x).run K)
    exact forall_congr fun x => Out.run_lab l K (o x)
  | .ref _ o => by
    show (∀ x : Nat, ((o x).lab l).run K) = (∀ x : Nat, (o x).run K)
    exact forall_congr fun x => Out.run_lab l K (o x)
  | .refs _ o => by
    show (∀ x : List Nat, ((o x).lab l).run K) = (∀ x : List Nat, (o x).run K)
    exact forall_congr fun x => Out.run_lab l K (o x)
  | .stuck => rfl
  | .fail _ => rfl

def XSt (st : St) (st' : St) : Prop := ObjsSub st.objs st'.objs

theorem XSt.refl (st : St) : XSt st st := ObjsSub.refl _

theorem XSt.trans {a b c : St} (h₁ : XSt a b) (h₂ : XSt b c) : XSt a c := ObjsSub.trans h₁ h₂

theorem XSt.write {st : St} {k : Nat} {o : SObj}
    (ho : st.obj k ≠ .none → o ≠ .none ∧ o.ref = (st.obj k).ref) : XSt st (st.write k o) := by
  intro j oj hj hn
  simp only [St.write, setAt, List.getElem?_set]
  by_cases e : k = j
  · subst e
    have hk : k < st.objs.length := (List.getElem?_eq_some_iff.1 hj).1
    have : st.obj k = oj := by simp [St.obj, getD_eq, hj]
    rw [this] at ho
    exact ⟨o, by simp [hk], (ho hn).1, (ho hn).2⟩
  · exact ⟨oj, by simp [e, hj], hn, rfl⟩

theorem XSt.push (st : St) (o : SObj) : XSt st (st.push o) := by
  intro j oj hj hn
  have hk : j < st.objs.length := (List.getElem?_eq_some_iff.1 hj).1
  exact ⟨oj, by simp [St.push, snoc, List.getElem?_append_left hk, hj], hn, rfl⟩

theorem All_mono {P P' : St → Prop} (hP : ∀ st, P st → P' st) : ∀ {o : Out}, Out.All P o → Out.All P' o
  | .ok _ st, h => hP st h
  | .obl _ _ _ o, h => All_mono hP (o := o) h
  | .hyp _ o, h => All_mono hP (o := o) h
  | .both a b, h => ⟨All_mono hP (o := a) h.1, All_mono hP (o := b) h.2⟩
  | .all _ _ o, h => fun x => All_mono hP (o := o x) (h x)
  | .ref _ o, h => fun x => All_mono hP (o := o x) (h x)
  | .refs _ o, h => fun x => All_mono hP (o := o x) (h x)
  | .stuck, h => h
  | .fail _, h => h

theorem All_aliasOut {P : St → Prop} {ok : SObj} {k : Nat} :
    ∀ (j : Nat) (objs : List SObj) {o : Out}, Out.All P o → Out.All P (aliasOut ok k j objs o)
  | _, [], _, h => h
  | j, oj :: rest, o, h => by
    unfold aliasOut
    split
    · exact All_aliasOut (j + 1) rest h
    · exact All_aliasOut (j + 1) rest h

theorem All_aliasOutC {P : St → Prop} {ok : SObj} {k : Nat} :
    ∀ (j : Nat) (objs : List SObj) {o : Out}, Out.All P o → Out.All P (aliasOutC ok k j objs o)
  | _, [], _, h => h
  | j, oj :: rest, o, h => by
    unfold aliasOutC
    split
    · exact All_aliasOutC (j + 1) rest h
    · exact All_aliasOutC (j + 1) rest h

theorem All_aliasOne {P : St → Prop} {objs : List SObj} {oj : SObj} :
    ∀ (ks : List Nat) {o : Out}, Out.All P o → Out.All P (aliasMany.aliasOne objs oj ks o)
  | [], _, h => h
  | k :: ks, o, h => by
    unfold aliasMany.aliasOne
    split
    · exact All_aliasOne ks h
    · exact All_aliasOne ks h

theorem All_aliasMany {P : St → Prop} {objs : List SObj} {ks : List Nat} :
    ∀ (j : Nat) (l : List SObj) {o : Out}, Out.All P o → Out.All P (aliasMany objs ks j l o)
  | _, [], _, h => h
  | j, oj :: rest, o, h => by
    unfold aliasMany
    split
    · exact All_aliasMany (j + 1) rest h
    · exact All_aliasOne ks (All_aliasMany (j + 1) rest h)

theorem All_havoc {P : St → Prop} {mods : List Nat} :
    ∀ (ns : List String) (ts : List Ty) (i : Nat) (xs : Ty.Ms ts) {K : Ty.Ms ts → List (List Nat) → Out},
      (∀ ys rss, Out.All P (K ys rss)) → Out.All P (havoc mods ns ts i xs K)
  | _, [], _, _, _, h => h _ _
  | ns, t :: ts, i, (x, xs), K, h => by
    unfold havoc
    split
    · intro rs y; exact All_havoc _ ts _ xs (fun _ _ => h _ _)
    · intro y; exact All_havoc _ ts _ xs (fun _ _ => h _ _)
    · exact All_havoc _ ts _ xs (fun _ _ => h _ _)

theorem XSt.ofUpdObj (t₀ k : Nat) (st : St) (t : Ty) (x : t.M) (rss : List (List Nat)) :
    XSt st (updObj t₀ k st t x rss).1 := by
  unfold updObj
  split
  · split
    · rename_i h; exact XSt.write (by rw [h]; intro; exact ⟨by simp, rfl⟩)
    · exact XSt.refl _
  · split
    · rename_i h; exact XSt.write (by rw [h]; intro; exact ⟨by simp, rfl⟩)
    · exact XSt.refl _
  · split
    · rename_i h; exact XSt.write (by rw [h]; intro; exact ⟨by simp, rfl⟩)
    · exact XSt.refl _
  · exact XSt.refl _

theorem XSt.ofUpdMods (mods : List Nat) (t₀ : Nat) :
    ∀ (ts : List Ty) (i : Nat) (vs : List SVal) (xs : Ty.Ms ts) (rss : List (List Nat)) (st : St),
      XSt st (updMods mods t₀ ts i vs xs rss st)
  | [], _, _, _, _, st => XSt.refl st
  | t :: ts, i, [], _, _, st => by unfold updMods; exact XSt.refl st
  | t :: ts, i, v :: vs, (x, xs), rss, st => by
    unfold updMods
    split
    · exact XSt.trans (XSt.ofUpdObj t₀ _ st t x rss) (XSt.ofUpdMods mods t₀ ts _ vs xs _ _)
    · exact XSt.ofUpdMods mods t₀ ts _ vs xs _ _

theorem All_retOut {P : St → Prop} (name : String) (fresh : Bool) (t₀ : Nat) (st : St) (t : Ty)
    {K : t.M → SVal → St → Out} (h : ∀ r v st', XSt st st' → Out.All P (K r v st')) :
    Out.All P (retOut name fresh t₀ st t K) := by
  cases t <;> simp only [retOut, Out.All] <;> intros <;> apply h <;> first | exact XSt.refl _ | exact XSt.push _ _

mutual
theorem All_returnShape {P : St → Prop} (fresh : Bool) (t₀ : Nat) :
    ∀ {t} (shape : ReturnShape t) (st : St) (K : t.M → SVal → St → Out),
      (∀ r v st', XSt st st' → Out.All P (K r v st')) → Out.All P (shape.out fresh t₀ st K)
  | _, .atom t track name, st, _, h => All_retOut name (fresh && track) t₀ st t h
  | _, .tuple fields, st, _, h => All_returnFields fresh t₀ fields st _ fun _ _ _ hs => h _ _ _ hs

theorem All_returnFields {P : St → Prop} (fresh : Bool) (t₀ : Nat) :
    ∀ {ts} (fields : ReturnFields ts) (st : St) (K : Ty.Ms ts → List SVal → St → Out),
      (∀ xs vs st', XSt st st' → Out.All P (K xs vs st')) → Out.All P (fields.out fresh t₀ st K)
  | _, .nil, st, _, h => h () [] st (XSt.refl st)
  | _, .cons head tail, st, _, h => All_returnShape fresh t₀ head st _ fun _ _ st' h₁ =>
    All_returnFields fresh t₀ tail st' _ fun _ _ _ h₂ => h _ _ _ (XSt.trans h₁ h₂)
end

theorem All_specOut (sg : TSpec) (lt : Ty.Ms sg.sig.params → Out → Out)
    (hlt : ∀ xs o, Out.All (XSt st) o → Out.All (XSt st) (lt xs o)) (vs : List SVal) :
    Out.All (XSt st) (specOut sg lt vs st) := by
  unfold specOut
  split
  · split
    · exact hlt _ _ (All_aliasMany _ _ (All_havoc _ _ _ _ fun _ _ =>
        All_returnShape _ _ _ _ _ fun _ _ _ h => XSt.trans (XSt.ofUpdMods _ _ _ _ _ _ _ _) h))
    · trivial
  · trivial

theorem All_symVV {st : St} {k : Nat} {e : Ty} {r : Nat} {refs : List Nat} {xss : List (List e.M)}
    {s : Stamp} {n : Nat} (hk : st.obj k = .vecvec e r refs xss s n) (v : SVal) :
    (∀ i, Out.All (XSt st) (symVVSet st k e r refs xss s v i)) ∧
      (∀ limit, Out.All (XSt st) (symVVPush limit st k e r refs xss s v)) := by
  have hx : ∀ o : SObj, o.ref = r → o ≠ .none → XSt st (st.write k o) := fun o h1 h2 =>
    XSt.write (fun _ => ⟨h2, by rw [hk, h1]; rfl⟩)
  refine ⟨fun i => ?_, fun limit => ?_⟩
  · unfold symVVSet
    split
    · exact All_aliasOut _ _ (hx _ rfl (by intro h; cases h))
    · trivial
  · unfold symVVPush
    split
    · exact All_aliasOut _ _ (hx _ rfl (by intro h; cases h))
    · trivial

theorem All_symSetMut (i : Nat) (vs : List SVal) (st : St) : Out.All (XSt st) (symSetMut i vs st) := by
  unfold symSetMut
  split
  · rename_i k v
    cases hk : st.obj k with
    | cell tag r fs s n =>
      simp only [symSetCell]
      split
      · exact All_aliasOutC _ _ (XSt.write (fun _ => ⟨(by intro h; cases h), (by rw [hk]; rfl)⟩))
      · trivial
    | _ => unfold symSetCell; trivial
  · trivial

theorem All_symVecGet (vs : List SVal) (st : St) : Out.All (XSt st) (symVecGet vs st) := by
  unfold symVecGet symVecRead
  repeat' split
  all_goals first | exact XSt.refl st | exact XSt.push _ _ | trivial

theorem All_symQueries (vs : List SVal) (st : St) :
    Out.All (XSt st) (symBoolEq vs st) ∧ (∀ op, Out.All (XSt st) (symBigShift op vs st)) ∧
    Out.All (XSt st) (symRangeLength vs st) ∧ Out.All (XSt st) (symStrConcat vs st) ∧
    Out.All (XSt st) (symStrLength vs st) ∧ (∀ t, Out.All (XSt st) (symVecSum t vs st)) ∧
    Out.All (XSt st) (symVecBigSum vs st) ∧
    (∀ n b t, Out.All (XSt st) (symVecExtreme n b t vs st)) ∧
    Out.All (XSt st) (symVecContains vs st) ∧ Out.All (XSt st) (symVecEq vs st) := by
  refine ⟨?_, fun op => ?_, ?_, ?_, ?_, fun t => ?_, ?_, fun n b t => ?_, ?_, ?_⟩
  · unfold symBoolEq
    split <;> first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial
  · unfold symBigShift
    split <;> first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial
  · unfold symRangeLength okI
    split <;> first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial
  · unfold symStrConcat
    split <;> first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial
  · unfold symStrLength okI
    split <;> first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial
  · unfold symVecSum okI
    repeat' split
    all_goals first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial
  · unfold symVecBigSum
    repeat' split
    all_goals first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial
  · unfold symVecExtreme
    repeat' split
    all_goals first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial
  · unfold symVecContains
    repeat' split
    all_goals first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial
  · unfold symVecEq
    repeat' split
    all_goals first | exact XSt.refl st | exact fun _ => XSt.refl st | trivial

theorem All_symVecShape (vs : List SVal) (st : St) :
    Out.All (XSt st) (symVecFirst vs st) ∧ Out.All (XSt st) (symVecLast vs st) ∧
    Out.All (XSt st) (symVecReverse vs st) ∧ Out.All (XSt st) (symVecReverseInPlace vs st) ∧
    Out.All (XSt st) (symVecClear vs st) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · unfold symVecFirst
    split
    · exact All_symVecGet _ _
    · trivial
  · unfold symVecLast
    repeat' split
    all_goals first | exact All_symVecGet _ _ | trivial
  · unfold symVecReverse
    repeat' split
    all_goals first | exact fun _ => XSt.push _ _ | trivial
  · unfold symVecReverseInPlace
    split
    · rename_i k
      cases hk : st.obj k with
      | vec =>
        simp only
        split
        · exact All_aliasOut _ _ (XSt.write (fun _ => ⟨by simp, by rw [hk]; rfl⟩))
        · trivial
      | vecvec => exact All_aliasOut _ _ (XSt.write (fun _ => ⟨by simp, by rw [hk]; rfl⟩))
      | _ => trivial
    · trivial
  · unfold symVecClear
    split
    · rename_i k
      cases hk : st.obj k with
      | vec | vecvec => exact All_aliasOut _ _ (XSt.write (fun _ => ⟨by simp, by rw [hk]; rfl⟩))
      | _ => trivial
    · trivial

theorem All_symBase (libs : List TSpec) (p : PrimTag) (vs : List SVal) (st : St) :
    Out.All (XSt st) (p.symBase libs vs st) := by
  cases p <;> simp only [PrimTag.symBase]
  case dict op k v =>
    unfold symDict
    split
    · cases op <;> exact XSt.refl st
    · trivial
  case boolEq => exact (All_symQueries vs st).1
  case bigShl | bigShr => exact (All_symQueries vs st).2.1 _
  case rangeLength => exact (All_symQueries vs st).2.2.1
  case strConcat => exact (All_symQueries vs st).2.2.2.1
  case strLength => exact (All_symQueries vs st).2.2.2.2.1
  case vecSum t => exact (All_symQueries vs st).2.2.2.2.2.1 t
  case vecBigSum => exact (All_symQueries vs st).2.2.2.2.2.2.1
  case vecMaximum t | vecMinimum t => exact (All_symQueries vs st).2.2.2.2.2.2.2.1 _ _ t
  case vecContains => exact (All_symQueries vs st).2.2.2.2.2.2.2.2.1
  case vecEq => exact (All_symQueries vs st).2.2.2.2.2.2.2.2.2
  case vecFirst => exact (All_symVecShape vs st).1
  case vecLast => exact (All_symVecShape vs st).2.1
  case vecReverse => exact (All_symVecShape vs st).2.2.1
  case vecReverseInPlace => exact (All_symVecShape vs st).2.2.2.1
  case vecClear => exact (All_symVecShape vs st).2.2.2.2
  case vecSize | vecIndices =>
    unfold symVecLen
    repeat' split
    all_goals first | exact XSt.refl st | trivial
  case vecAppend limit delta =>
    unfold symVecAppend
    split
    · rename_i k _
      cases hk : st.obj k with
      | vec | vecvec =>
        simp only
        split
        · exact All_aliasOut _ _ (XSt.write (fun _ => ⟨by simp, by rw [hk]; rfl⟩))
        · trivial
      | _ => trivial
    · trivial
  all_goals try unfold symId
  all_goals try unfold symArith
  all_goals try unfold symFloat1
  all_goals try unfold symFloat2
  all_goals try unfold symIntToFloat
  all_goals try unfold symUnary
  all_goals try unfold symDivLike
  all_goals try unfold symRemLike
  all_goals try unfold symExact
  all_goals try unfold withIntPair
  all_goals try unfold symWrap
  all_goals try unfold symBit2
  all_goals try unfold symBit1
  all_goals try unfold symToInt
  all_goals try unfold symToBig
  all_goals try unfold symCmp
  all_goals try unfold symBig
  all_goals try unfold symBigUnary
  all_goals try unfold symBigPow
  all_goals try unfold symBigDiv
  all_goals try unfold symNot
  all_goals try unfold symAnd
  all_goals try unfold symOr
  all_goals try unfold symEgal
  all_goals try unfold symGuardDiv
  all_goals try unfold symGuardNonzero
  all_goals try unfold symGuardToInt
  all_goals try unfold symGuardIndex
  all_goals try unfold symVecLen
  all_goals try unfold symField
  all_goals try unfold symDefinedField
  all_goals try unfold symStrEq
  all_goals try unfold symStructOfTuple
  all_goals try unfold symIter
  all_goals try unfold symUnitRange
  all_goals try unfold symRangeFirst
  all_goals try unfold symRangeNextA
  all_goals try unfold symOneTo
  all_goals try unfold symOneToFirst
  all_goals try unfold symOneToNext
  all_goals try unfold symVecEmpty
  all_goals try unfold symVecEmptyVV
  all_goals try unfold symVecGet
  all_goals try unfold symVecIter
  all_goals try unfold symVecRead
  all_goals try unfold symVecSet
  all_goals try unfold symVecSort
  all_goals try unfold symVecPush
  all_goals try unfold symVecCopy
  all_goals try unfold symVecConcat
  all_goals try unfold symVecSlice
  all_goals try unfold symVecOf
  all_goals try unfold symVecFill
  all_goals try unfold symVecPop
  all_goals try unfold symVecJunk
  all_goals try unfold symExt
  all_goals try unfold symNewMutT
  all_goals try unfold symNewMut
  all_goals try unfold symNewMutJunk
  all_goals try unfold symGetMut
  all_goals try unfold symIsAssigned
  all_goals try unfold symIsa
  all_goals try unfold symAssert
  all_goals (repeat' split)
  all_goals try simp only [Out.All, okI, symRangeNext, iterResult, XSt.refl, and_self, implies_true, XSt.push]
  all_goals first
    | exact All_aliasOut _ _ (XSt.write (by rename_i h _; rw [h]; intro; exact ⟨by simp, rfl⟩))
    | exact All_aliasOut _ _ (XSt.write (by rename_i h _ _ _; rw [h]; intro; exact ⟨by simp, rfl⟩))
    | exact All_aliasOut _ _ (XSt.write (by rename_i h; rw [h]; intro; exact ⟨by simp, rfl⟩))
    | exact All_aliasOut _ _ (XSt.write (by rename_i h _ _; rw [h]; intro; exact ⟨by simp, rfl⟩))
    | exact All_specOut _ _ (fun _ _ h => h) _
    | exact (All_symVV (by assumption) _).1 _
    | exact (All_symVV (by assumption) _).2 _
    | exact All_symSetMut _ _ _
    | skip

theorem All_sym (libs : List TSpec) (p : PrimTag) (vs : List SVal) (st : St) :
    Out.All (XSt st) (p.sym libs vs st) := by
  unfold PrimTag.sym
  split
  · split
    · exact All_symBase _ _ _ _
    · trivial
  · exact All_symBase _ _ _ _
  · exact All_symBase _ _ _ _

theorem All_symW (wrap : Bool) (libs : List TSpec) (p : PrimTag) (vs : List SVal) (st : St) :
    Out.All (XSt st) (p.symW wrap libs vs st) := by
  unfold PrimTag.symW
  split
  · exact All_sym _ _ _ _
  · split
    all_goals first
      | exact All_sym _ _ _ _
      | (unfold symWrapArith withIntPair; split
         · exact XSt.refl st
         · trivial)
      | (unfold symWrapUnary; split
         · exact XSt.refl st
         · trivial)

end SS

end Vjl.Logic
