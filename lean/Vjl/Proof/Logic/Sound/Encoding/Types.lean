/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Encoding.Basic

namespace Vjl.Logic

variable {element : Ty}

theorem holds_ok {h : Heap} {w : Value} : ∀ {t : Ty} {x : t.M}, Ty.Holds h t w x → Ty.ok t x
  | .vec _, _, ⟨_, _, H⟩ => H.2
  | .vecvec _, xss, ⟨_, _, _, H⟩ => by
    refine ⟨fun xs hxs => ?_, H.2.2.1⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hxs
    have := (H.2.2.2 k hk).2
    simpa [List.getD_eq_getElem?_getD, hk] using this
  | .int _, _, H => H.2
  | .big, _, H => H.2
  | .bool, _, H => H.2
  | .float, _, H => H.2
  | .str, _, H => H.2
  | .nothing, _, H => H.2
  | .sym _, _, H => H.2
  | .tagged _ _, _, H => H.2
  | .raw, _, H => H.2
  | .tuple _, _, H => H.2
  | .struct _ _, _, H => H.2
  | .list _, _, H => H.2
  | .mstruct _ _, _, ⟨_, _, _, H⟩ => H

theorem Ty.enc_inj (t : Ty) : ∀ x y : t.M, Ty.enc t x = Ty.enc t y → x = y := by
  induction t using Ty.rec
    (motive_2 := fun ts => ∀ x y : Ty.Ms ts, Ty.encs ts x = Ty.encs ts y → x = y) with
  | tagged _ _ _ ih => exact ih
  | int t => intro x y h; simp only [Ty.enc] at h; injection h
  | big => intro x y h; simp only [Ty.enc] at h; injection h
  | bool => intro x y h; simp only [Ty.enc] at h; injection h
  | float => intro x y h; simp only [Ty.enc] at h; injection h
  | str => intro x y h; simp only [Ty.enc] at h; injection h
  | nothing => intro x y _; rfl
  | sym g => intro x y _; rfl
  | raw => intro x y h; exact h
  | tuple fs ih => intro x y h; simp only [Ty.enc] at h; injection h with h; exact ih x y h
  | struct g fs ih => intro x y h; simp only [Ty.enc] at h; injection h with _ h; exact ih x y h
  | vec e ih =>
    intro x y h; simp only [Ty.enc] at h; injection h with h
    exact (List.map_inj_right ih).mp h
  | list e ih =>
    intro x y h; simp only [Ty.enc] at h; injection h with h
    exact (List.map_inj_right ih).mp h
  | mstruct g fs ih => intro x y h; simp only [Ty.enc] at h; injection h with _ h; exact ih x y h
  | vecvec e ih =>
    intro x y h; simp only [Ty.enc] at h; injection h with h
    refine (List.map_inj_right ?_).mp h
    intro a b hab
    injection hab with hab
    exact (List.map_inj_right ih).mp hab
  | nil => rename_i x y _; cases x; cases y; rfl
  | cons t ts iht ihts =>
    rename_i x y h
    obtain ⟨x, xs⟩ := x
    obtain ⟨y, ys⟩ := y
    simp only [Ty.encs, List.cons.injEq] at h
    rw [iht x y h.1, ihts xs ys h.2]

theorem Ty.encs_inj (ts : List Ty) (x y : Ty.Ms ts) (h : Ty.encs ts x = Ty.encs ts y) : x = y :=
  Ty.enc_inj (.tuple ts) x y (by simp only [Ty.enc, h])

theorem IsVec.unique {α : Type} {h : Heap} {r : Nat} {enc : α → Value} {ok ok' : α → Prop}
    {xs ys : List α} (hinj : ∀ a b, enc a = enc b → a = b) (H₁ : IsVec h r enc ok xs element)
    (H₂ : IsVec h r enc ok' ys element) : xs = ys := by
  have e := H₁.1.symm.trans H₂.1
  simp only [Option.some.injEq, Obj.vec.injEq, eq_self, and_true] at e
  exact (List.map_inj_right hinj).mp e

theorem IsVec.distinct_elements {h : Heap} {r q : Nat} {a b : Ty}
    {encode : α → Value} {ok : α → Prop} {xs : List α}
    {encode' : β → Value} {ok' : β → Prop} {ys : List β}
    (hx : IsVec h r encode ok xs a) (hy : IsVec h q encode' ok' ys b)
    (different : Ty.beq a b = false) : r ≠ q := by
  intro same
  subst q
  have equal := (Obj.vec.inj (Option.some.inj (hx.1.symm.trans hy.1))).2
  rw [equal, Ty.beq_refl] at different
  cases different

theorem IsVecVec.unique {α : Type} {h : Heap} {r : Nat} {refs refs' : List Nat} {enc : α → Value}
    {ok ok' : α → Prop} {xss yss : List (List α)} (hinj : ∀ a b, enc a = enc b → a = b)
    (H₁ : IsVecVec h r refs enc ok xss element) (H₂ : IsVecVec h r refs' enc ok' yss element) :
    refs = refs' ∧ xss = yss := by
  have e := H₁.1.symm.trans H₂.1
  simp only [Option.some.injEq, Obj.vec.injEq, eq_self, and_true] at e
  have hr : refs = refs' := (List.map_inj_right (fun a b h => by injection h)).mp e
  subst hr
  refine ⟨rfl, List.ext_getElem (by rw [← H₁.2.1, H₂.2.1]) ?_⟩
  intro k h1 h2
  have a := H₁.2.2.2 k h1
  have b := H₂.2.2.2 k h2
  have ea : xss.getD k [] = xss[k] := by simp [List.getD_eq_getElem?_getD, h1]
  have eb : yss.getD k [] = yss[k] := by simp [List.getD_eq_getElem?_getD, h2]
  rw [ea] at a
  rw [eb] at b
  exact IsVec.unique hinj a b

theorem Ty.Holds.unique {h : Heap} {t : Ty} {w : Value} {x y : t.M} (hx : Ty.Holds h t w x)
    (hy : Ty.Holds h t w y) : x = y := by
  cases t with
  | vec e =>
    obtain ⟨r, rfl, hx⟩ := hx
    obtain ⟨r', e', hy⟩ := hy
    injection e' with e'
    subst e'
    exact IsVec.unique (Ty.enc_inj e) hx hy
  | vecvec e =>
    obtain ⟨r, refs, rfl, hx⟩ := hx
    obtain ⟨r', refs', e', hy⟩ := hy
    injection e' with e'
    subst e'
    exact (IsVecVec.unique (Ty.enc_inj e) hx hy).2
  | mstruct g fs =>
    obtain ⟨r, rfl, hx1, _⟩ := hx
    obtain ⟨r', e', hy1, _⟩ := hy
    injection e' with e'
    subst e'
    rw [hx1] at hy1
    simp only [Option.some.injEq, Obj.mut.injEq] at hy1
    exact Ty.encs_inj fs x y hy1.2
  | _ => exact Ty.enc_inj _ x y (hx.1.symm.trans hy.1)

theorem Ty.HoldsAll.unique {h : Heap} : ∀ {ts : List Ty} {ws : List Value} {xs ys : Ty.Ms ts},
    Ty.HoldsAll h ts ws xs → Ty.HoldsAll h ts ws ys → xs = ys
  | [], _, _, _, _, _ => rfl
  | _ :: _, _, (_, _), (_, _), ⟨_, _, e₁, h₁, H₁⟩, ⟨_, _, e₂, h₂, H₂⟩ => by
    rw [e₁] at e₂
    injection e₂ with ew ews
    subst ew ews
    rw [Ty.Holds.unique h₁ h₂, Ty.HoldsAll.unique H₁ H₂]

theorem Ty.sval_enc (objs : List SObj) (t : Ty) : ∀ x : t.M, Ty.ok t x →
    SVal.Enc objs (Ty.sval t x) (Ty.enc t x) := by
  induction t using Ty.rec
    (motive_2 := fun ts => ∀ x : Ty.Ms ts, Ty.oks ts x →
      SVal.Encs objs (Ty.svals ts x) (Ty.encs ts x)) with
  | tagged _ _ _ ih => exact ih
  | int t => intro x h; exact .int h
  | big => intro x _; exact .big
  | bool => intro x _; exact .prop Iff.rfl
  | float => intro x _; exact .raw
  | str => intro x _; exact .raw
  | nothing => intro x _; exact .nothing
  | sym g => intro x _; exact .sym
  | raw => intro x _; exact .raw
  | tuple fs ih => intro x h; exact .tuple (ih x h)
  | struct g fs ih => intro x h; exact .struct (ih x h)
  | vec e _ => intro x h; exact .val h
  | vecvec e _ => intro x h; exact .val h
  | list e _ => intro x h; exact .val h
  | mstruct g fs _ => intro x h; exact .val h
  | nil => exact .nil
  | cons t ts iht ihts =>
    rename_i x h
    obtain ⟨x, xs⟩ := x
    exact .cons (iht x h.1) (ihts xs h.2)

theorem Ty.svals_encs (objs : List SObj) (fs : List Ty) (x : Ty.Ms fs) (h : Ty.oks fs x) :
    SVal.Encs objs (Ty.svals fs x) (Ty.encs fs x) := by
  have := Ty.sval_enc objs (.tuple fs) x h
  cases this with
  | tuple hs => exact hs

theorem Ty.holds_pure {h : Heap} {t : Ty} {w : Value} {x : t.M} (ht : t.isPure = true) :
    Ty.Holds h t w x ↔ (w = Ty.enc t x ∧ Ty.ok t x) := by
  cases t <;> first | exact Iff.rfl | cases ht

theorem castVal_eq {t' t : Ty} {x : t'.M} {y : t.M} (H : castVal t' t x = some y) :
    ∃ e : t' = t, y = castT (congrArg Ty.M e) x := by
  unfold castVal at H
  split at H
  · rename_i hb
    exact ⟨Ty.eq_of_beq t' t hb, (Option.some.inj H).symm⟩
  · cases H

theorem castVal_sound {objs : List SObj} {t' t : Ty} {x : t'.M} {y : t.M} {w : Value}
    (H : castVal t' t x = some y) (He : SVal.Enc objs (.val t' x) w) : w = Ty.enc t y ∧ Ty.ok t y := by
  obtain ⟨rfl, rfl⟩ := castVal_eq H
  cases He with
  | val hok => exact ⟨rfl, hok⟩

theorem SVal.closed_sound {objs : List SObj} (v : SVal) : ∀ {w w' : Value},
    SVal.closed v = some w' → SVal.Enc objs v w → w = w' := by
  induction v using SVal.rec
    (motive_2 := fun vs => ∀ {ws ws' : List Value},
      SVal.closeds vs = some ws' → SVal.Encs objs vs ws → ws = ws') with
  | tuple vs ih =>
    intro w w' H He
    cases He with
    | tuple hs =>
      simp only [SVal.closed] at H
      split at H
      · rename_i ws' hc; cases H; rw [ih hc hs]
      · cases H
  | struct g vs ih =>
    intro w w' H He
    cases He with
    | struct hs =>
      simp only [SVal.closed] at H
      split at H
      · rename_i ws' hc; cases H; rw [ih hc hs]
      · cases H
  | nil =>
    rename_i ws ws' H He
    cases He
    simp only [SVal.closeds] at H
    cases H; rfl
  | cons v vs ihv ihvs =>
    rename_i ws ws' H He
    cases He with
    | cons h1 h2 =>
      simp only [SVal.closeds] at H
      split at H
      · rename_i a as ha has; cases H; rw [ihv ha h1, ihvs has h2]
      · cases H
  | _ =>
    intro w w' H He
    cases He <;> simp only [SVal.closed] at H <;> first | (cases H; rfl) | cases H

theorem Ty.ofSValP_sound {objs : List SObj} (t : Ty) : ∀ {v : SVal} {w : Value} {x : t.M},
    Ty.ofSValP t v = some x → SVal.Enc objs v w → w = Ty.enc t x ∧ Ty.ok t x := by
  induction t using Ty.rec
    (motive_2 := fun ts => ∀ {vs : List SVal} {ws : List Value} {xs : Ty.Ms ts},
      Ty.ofSValsP ts vs = some xs → SVal.Encs objs vs ws → ws = Ty.encs ts xs ∧ Ty.oks ts xs) with
  | tagged _ _ _ ih => intro v w x H He; exact ih H He
  | int t =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
    rename_i t' a
    cases hb : IntTy.beqL t' t <;> simp only [hb] at H <;> try (cases H; done)
    obtain rfl := Option.some.inj H
    cases IntTy.eq_of_beqL hb
    cases He with
    | int hr => exact ⟨rfl, hr⟩
  | big =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
    obtain rfl := Option.some.inj H; cases He; exact ⟨rfl, trivial⟩
  | bool =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
    · obtain rfl := Option.some.inj H; cases He; exact ⟨rfl, trivial⟩
    · obtain rfl := Option.some.inj H
      cases He with
      | prop hb =>
        rename_i k p b
        refine ⟨?_, trivial⟩
        show Value.bool b = Value.bool (@decide p (Classical.propDecidable p))
        congr 1
        cases b <;> simp_all
  | nothing =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
    cases He; exact ⟨rfl, trivial⟩
  | sym g =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
    rename_i g'
    cases hb : Nat.beq g g' <;> simp only [hb] at H <;> try (cases H; done)
    cases Nat.eq_of_beq_eq_true hb
    cases He; exact ⟨rfl, trivial⟩
  | raw =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H
    case val => exact castVal_sound H He
    all_goals exact ⟨SVal.closed_sound _ H He, trivial⟩
  | float =>
    intro v w x H He
    cases v with
    | raw u =>
      cases u <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
      obtain rfl := Option.some.inj H; cases He; exact ⟨rfl, trivial⟩
    | val => simp only [Ty.ofSValP] at H; exact castVal_sound H He
    | _ => simp only [Ty.ofSValP] at H <;> cases H
  | str =>
    intro v w x H He
    cases v with
    | raw u =>
      cases u <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
      obtain rfl := Option.some.inj H; cases He; exact ⟨rfl, trivial⟩
    | val => simp only [Ty.ofSValP] at H; exact castVal_sound H He
    | _ => simp only [Ty.ofSValP] at H <;> cases H
  | tuple fs ih =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
    cases He with
    | tuple hs =>
      obtain ⟨e, ok⟩ := ih H hs
      exact ⟨by rw [e]; rfl, ok⟩
  | struct g fs ih =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
    rename_i g' vs
    cases hb : Nat.beq g g' <;> simp only [hb] at H <;> try (cases H; done)
    cases Nat.eq_of_beq_eq_true hb
    cases He with
    | struct hs =>
      obtain ⟨e, ok⟩ := ih H hs
      exact ⟨by rw [e]; rfl, ok⟩
  | vec e _ =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
  | vecvec e _ =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
  | list e _ =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
  | mstruct g fs _ =>
    intro v w x H He
    cases v <;> simp only [Ty.ofSValP] at H <;> try (cases H; done)
    case val => exact castVal_sound H He
  | nil =>
    rename_i vs ws xs H He
    cases vs <;> simp only [Ty.ofSValsP] at H <;> try (cases H; done)
    cases He
    exact ⟨rfl, trivial⟩
  | cons t ts iht ihts =>
    rename_i vs ws xs H He
    cases vs with
    | nil => simp only [Ty.ofSValsP] at H; cases H
    | cons v vs =>
      cases He with
      | cons hv hvs =>
        simp only [Ty.ofSValsP] at H
        split at H
        · rename_i x' xs' e1 e2
          obtain rfl := Option.some.inj H
          obtain ⟨a, b⟩ := iht e1 hv
          obtain ⟨c, d⟩ := ihts e2 hvs
          exact ⟨by rw [a, c]; rfl, b, d⟩
        · cases H

theorem Ty.ofSVal_eq_pure (objs : List SObj) {t : Ty} (ht : t.isPure = true) (v : SVal)
    (hv : ∀ t' x, v ≠ .val t' x) : Ty.ofSVal objs t v = Ty.ofSValP t v := by
  cases v <;> first | exact absurd rfl (hv _ _) | (cases t <;> first | rfl | cases ht)

theorem castVal_holds {objs : List SObj} {h : Heap} {t' t : Ty} {x : t'.M} {y : t.M} {w : Value}
    (hp : t.isPure = true) (H : castVal t' t x = some y) (He : SVal.Enc objs (.val t' x) w) :
    Ty.Holds h t w y :=
  (Ty.holds_pure hp).mpr (castVal_sound H He)

theorem SObj.holds_of_get {objs : List SObj} {h : Heap} (hobjs : ∀ o ∈ objs, o.Holds h) {k : Nat}
    {o : SObj} (hk : objs[k]? = some o) : o.Holds h :=
  hobjs o (List.mem_of_getElem? hk)

theorem getD_of_get {objs : List SObj} {k : Nat} {o : SObj} (hk : objs[k]? = some o) :
    getD objs k .none = o := by
  rw [getD_eq, hk]; rfl

theorem SObj.cellAs_eq {g : Nat} {fs : List Ty} {o : SObj} {x : Ty.Ms fs} (H : o.cellAs g fs = some x) :
    ∃ r vs s n, o = .cell g r vs s n ∧ Ty.ofSValsP fs vs = some x := by
  cases o with
  | cell tag r vs s n =>
    simp only [SObj.cellAs] at H
    split at H
    · rename_i hb
      cases Nat.eq_of_beq_eq_true hb
      exact ⟨r, vs, s, n, rfl, H⟩
    · cases H
  | _ => cases H

theorem SObj.cellAs_holds {h : Heap} {g : Nat} {fs : List Ty} {o : SObj} {x : Ty.Ms fs} (ho : o.Holds h)
    (H : o.cellAs g fs = some x) : Ty.Holds h (.mstruct g fs) (.ref o.ref) x := by
  obtain ⟨r, vs, s, n, rfl, hx⟩ := SObj.cellAs_eq H
  obtain ⟨ws, hw, he⟩ := ho
  obtain ⟨e1, e2⟩ := Ty.ofSValP_sound (objs := []) (.tuple fs) (v := .tuple vs) (w := .tuple ws) hx (.tuple he)
  injection e1 with e1
  exact ⟨r, rfl, by rw [hw, e1], e2⟩

theorem Ty.ofSVal_holds_at {objs : List SObj} {h : Heap} (t : Ty) {v : SVal} {w : Value} {x : t.M}
    (hobj : ∀ k o, v = .obj k → objs[k]? = some o → o.Holds h)
    (H : Ty.ofSVal objs t v = some x) (He : SVal.Enc objs v w) : Ty.Holds h t w x := by
  by_cases hv : ∃ t' y, v = .val t' y
  · obtain ⟨t', y, rfl⟩ := hv
    cases hp : Ty.isPure t with
    | false =>
      have H' : (match Ty.isPure t with
        | true => castVal t' t y
        | false => none) = some x := by cases t <;> exact H
      rw [hp] at H'; cases H'
    | true =>
      have H' : (match Ty.isPure t with
        | true => castVal t' t y
        | false => none) = some x := by cases t <;> exact H
      rw [hp] at H'
      exact castVal_holds hp H' He
  have hv' : ∀ t' y, v ≠ .val t' y := fun t' y e => hv ⟨t', y, e⟩
  cases t with
  | vec e =>
    cases v <;> simp only [Ty.ofSVal, Ty.ofSValP] at H <;> try (cases H; done)
    rename_i k
    obtain ⟨o, hk, _, rfl⟩ := SObj.enc_live He
    rw [getD_of_get hk] at H
    obtain ⟨r, s, n, rfl⟩ := SObj.vecAs_eq H
    exact ⟨r, rfl, hobj k _ rfl hk⟩
  | vecvec e =>
    cases v <;> simp only [Ty.ofSVal, Ty.ofSValP] at H <;> try (cases H; done)
    rename_i k
    obtain ⟨o, hk, _, rfl⟩ := SObj.enc_live He
    rw [getD_of_get hk] at H
    obtain ⟨r, refs, s, n, rfl⟩ := SObj.vecvecAs_eq H
    exact ⟨r, refs, rfl, hobj k _ rfl hk⟩
  | mstruct g fs =>
    cases v <;> simp only [Ty.ofSVal, Ty.ofSValP] at H <;> try (cases H; done)
    rename_i k
    obtain ⟨o, hk, _, rfl⟩ := SObj.enc_live He
    rw [getD_of_get hk] at H
    exact SObj.cellAs_holds (hobj k _ rfl hk) H
  | _ =>
    rw [Ty.ofSVal_eq_pure objs rfl _ hv'] at H
    exact (Ty.holds_pure rfl).mpr (Ty.ofSValP_sound _ H He)

theorem Ty.ofSVal_holds {objs : List SObj} {h : Heap} (hobjs : ∀ o ∈ objs, o.Holds h) (t : Ty)
    {v : SVal} {w : Value} {x : t.M} (H : Ty.ofSVal objs t v = some x) (He : SVal.Enc objs v w) :
    Ty.Holds h t w x :=
  Ty.ofSVal_holds_at t (fun _ _ _ hk => SObj.holds_of_get hobjs hk) H He

theorem Ty.ofSVals_holds {objs : List SObj} {h : Heap} (hobjs : ∀ o ∈ objs, o.Holds h) :
    ∀ (ts : List Ty) {vs : List SVal} {ws : List Value} {xs : Ty.Ms ts},
    Ty.ofSVals objs ts vs = some xs → SVal.Encs objs vs ws → Ty.HoldsAll h ts ws xs
  | [], vs, ws, xs, H, He => by
    cases vs with
    | nil => cases He; rfl
    | cons => simp only [Ty.ofSVals] at H; cases H
  | t :: ts, vs, ws, xs, H, He => by
    cases vs with
    | nil => simp only [Ty.ofSVals] at H; cases H
    | cons v vs =>
      cases He with
      | cons hv hvs =>
        simp only [Ty.ofSVals] at H
        split at H
        · rename_i x' xs' e1 e2
          cases H
          exact ⟨_, _, rfl, Ty.ofSVal_holds hobjs t e1 hv, Ty.ofSVals_holds hobjs ts e2 hvs⟩
        · cases H

theorem castVal_self (t : Ty) (x : t.M) : castVal t t x = some x := by
  unfold castVal
  split
  · rfl
  · rename_i hb; rw [Ty.beq_refl] at hb; cases hb

theorem Ty.ofSValP_sval (t : Ty) : ∀ x : t.M, Ty.ofSValP t (Ty.sval t x) = some x := by
  induction t using Ty.rec
    (motive_2 := fun ts => ∀ xs : Ty.Ms ts, Ty.ofSValsP ts (Ty.svals ts xs) = some xs) with
  | tagged _ _ _ ih => exact ih
  | int t => intro x; simp [Ty.sval, Ty.ofSValP, IntTy.beqL_refl]
  | bool => intro x; cases x <;> simp [Ty.sval, Ty.ofSValP]
  | sym g => intro x; simp [Ty.sval, Ty.ofSValP, Nat.beq_refl]
  | tuple fs ih => intro x; simp only [Ty.sval, Ty.ofSValP]; exact ih x
  | struct g fs ih => intro x; simp only [Ty.sval, Ty.ofSValP, Nat.beq_refl]; exact ih x
  | vec e _ => intro x; simp only [Ty.sval, Ty.ofSValP]; exact castVal_self _ x
  | vecvec e _ => intro x; simp only [Ty.sval, Ty.ofSValP]; exact castVal_self _ x
  | list e _ => intro x; simp only [Ty.sval, Ty.ofSValP]; exact castVal_self _ x
  | mstruct g fs _ => intro x; simp only [Ty.sval, Ty.ofSValP]; exact castVal_self _ x
  | nil => rename_i xs; cases xs; rfl
  | cons t ts iht ihts =>
    rename_i xs
    obtain ⟨x, xs⟩ := xs
    simp only [Ty.svals, Ty.ofSValsP, iht x, ihts xs]
  | _ => intro x; rfl

theorem Ty.ofSValsP_svals (fs : List Ty) (x : Ty.Ms fs) : Ty.ofSValsP fs (Ty.svals fs x) = some x :=
  Ty.ofSValP_sval (.tuple fs) x

mutual
theorem SVal.Enc.func {objs : List SObj} : ∀ {v : SVal} {w w' : Value}, SVal.Enc objs v w →
    SVal.Enc objs v w' → w = w'
  | _, _, _, .int _, .int _ => rfl
  | _, _, _, .big, .big => rfl
  | _, _, _, .lit, .lit => rfl
  | _, _, _, .prop h1, .prop h2 => by
    rename_i b b'
    congr 1
    cases b <;> cases b' <;> simp_all
  | _, _, _, .nothing, .nothing => rfl
  | _, _, _, .sym, .sym => rfl
  | _, _, _, .tuple h1, .tuple h2 => by rw [SVal.Encs.func h1 h2]
  | _, _, _, .struct h1, .struct h2 => by rw [SVal.Encs.func h1 h2]
  | _, _, _, .obj hk _, .obj hk' _ => by rw [hk] at hk'; cases hk'; rfl
  | _, _, _, .raw, .raw => rfl
  | _, _, _, .val _, .val _ => rfl

theorem SVal.Encs.func {objs : List SObj} : ∀ {vs : List SVal} {ws ws' : List Value}, SVal.Encs objs vs ws →
    SVal.Encs objs vs ws' → ws = ws'
  | _, _, _, .nil, .nil => rfl
  | _, _, _, .cons h hs, .cons h' hs' => by rw [SVal.Enc.func h h', SVal.Encs.func hs hs']
end

end Vjl.Logic
