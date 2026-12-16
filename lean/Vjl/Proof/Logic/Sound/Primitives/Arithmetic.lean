/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Sound.Primitives.Outcomes

namespace Vjl.Logic

variable {c : RCtx} {st : St} {env : Env} {h : Heap} {K : SVal → St → Prop} {vs : List SVal}
  {ws : List Value}

theorem Encs.one {objs : List SObj} {a : SVal} {ws : List Value} (H : SVal.Encs objs [a] ws) :
    ∃ wa, ws = [wa] ∧ SVal.Enc objs a wa := by
  cases H with
  | cons ha H => cases H; exact ⟨_, rfl, ha⟩

theorem Encs.two {objs : List SObj} {a b : SVal} {ws : List Value} (H : SVal.Encs objs [a, b] ws) :
    ∃ wa wb, ws = [wa, wb] ∧ SVal.Enc objs a wa ∧ SVal.Enc objs b wb := by
  cases H with
  | cons ha H => cases H with
    | cons hb H => cases H; exact ⟨_, _, rfl, ha, hb⟩

theorem Encs.three {objs : List SObj} {a b d : SVal} {ws : List Value}
    (H : SVal.Encs objs [a, b, d] ws) :
    ∃ wa wb wd, ws = [wa, wb, wd] ∧ SVal.Enc objs a wa ∧ SVal.Enc objs b wb ∧ SVal.Enc objs d wd := by
  cases H with
  | cons ha H => cases H with
    | cons hb H => cases H with
      | cons hd H => cases H; exact ⟨_, _, _, rfl, ha, hb, hd⟩

theorem Encs.nil_inv {objs : List SObj} {ws : List Value} (H : SVal.Encs objs [] ws) : ws = [] := by
  cases H; rfl

theorem Enc.int_inv {objs : List SObj} {t : IntTy} {a : Int} {w : Value}
    (H : SVal.Enc objs (.int t a) w) : w = .int t a ∧ t.InRange a := by
  cases H with
  | int h => exact ⟨rfl, h⟩

theorem Enc.big_inv {objs : List SObj} {a : Int} {w : Value} (H : SVal.Enc objs (.big a) w) :
    w = .big a := by
  cases H; rfl

theorem Enc.lit_inv {objs : List SObj} {b : Bool} {w : Value} (H : SVal.Enc objs (.lit b) w) :
    w = .bool b := by
  cases H; rfl

theorem Enc.prop_inv {objs : List SObj} {k : Kind} {p : Prop} {w : Value}
    (H : SVal.Enc objs (.prop k p) w) : ∃ b, w = .bool b ∧ (b = true ↔ p) := by
  cases H with
  | prop h => exact ⟨_, rfl, h⟩

theorem Enc.tuple_inv {objs : List SObj} {vs : List SVal} {w : Value}
    (H : SVal.Enc objs (.tuple vs) w) : ∃ ws, w = .tuple ws ∧ SVal.Encs objs vs ws := by
  cases H with
  | tuple h => exact ⟨_, rfl, h⟩

theorem Enc.struct_inv {objs : List SObj} {g : Nat} {vs : List SVal} {w : Value}
    (H : SVal.Enc objs (.struct g vs) w) : ∃ ws, w = .struct g ws ∧ SVal.Encs objs vs ws := by
  cases H with
  | struct h => exact ⟨_, rfl, h⟩

theorem Enc.bool_of {objs : List SObj} {k : Kind} {p : Prop} [Decidable p] :
    SVal.Enc objs (.prop k p) (.bool (decide p)) := .prop decide_eq_true_iff

theorem sameTy_two {t s₁ s₂ : IntTy} {a b : Int} (H : sameTy t [.int s₁ a, .int s₂ b] = true) :
    s₁ = t ∧ s₂ = t := by
  simp only [sameTy, band] at H
  cases h1 : IntTy.beqL s₁ t <;> rw [h1] at H
  · cases H
  · cases h2 : IntTy.beqL s₂ t <;> rw [h2] at H
    · cases H
    · exact ⟨IntTy.eq_of_beqL h1, IntTy.eq_of_beqL h2⟩

theorem sameTy_one {t s : IntTy} {a : Int} (H : sameTy t [.int s a] = true) : s = t := by
  simp only [sameTy, band] at H
  cases h : IntTy.beqL s t <;> rw [h] at H
  · cases H
  · exact IntTy.eq_of_beqL h

theorem withIntPair_sound {t : IntTy} {step : Int → Int → Out} {P : Prim}
    (args : SVal.Encs st.objs vs ws) (run : (withIntPair t vs step).run K)
    (pair : ∀ a b, t.InRange a → t.InRange b → (step a b).run K →
      SymOk c st env K (P [.int t a, .int t b] h)) : SymOk c st env K (P ws h) := by
  unfold withIntPair at run
  split at run
  · rename_i s₁ a s₂ b types
    obtain ⟨rfl, rfl⟩ := sameTy_two types
    obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two args
    obtain ⟨rfl, ia⟩ := Enc.int_inv ha
    obtain ⟨rfl, ib⟩ := Enc.int_inv hb
    exact pair a b ia ib run
  · exact run.elim

theorem symArith_sound (t : IntTy) (op : Int → Int → Int) (P : Prim)
    (hP : ∀ a b h, P [.int t a, .int t b] h = some (.int t (t.wrap (op a b)), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symArith t op vs st).run K) :
    SymOk c st env K (P ws h) := by
  apply withIntPair_sound hvs H
  intro a b _ _ ok
  rw [hP]
  revert ok
  cases t.signed
  · exact fun ok => SymOk.pure hR (.int (IntTy.wrap_inRange t _)) ok
  · intro ok
    rw [IntTy.wrap_eq_self ok.1]
    exact SymOk.pure hR (.int ok.1) ok.2

theorem symWrapArith_sound (t : IntTy) (op : Int → Int → Int) (P : Prim)
    (hP : ∀ a b h, P [.int t a, .int t b] h = some (.int t (t.wrap (op a b)), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symWrapArith t op vs st).run K) :
    SymOk c st env K (P ws h) := by
  apply withIntPair_sound hvs H
  intro a b _ _ ok
  rw [hP]
  exact SymOk.pure hR (.int (IntTy.wrap_inRange t _)) ok

theorem tmod_inRange {t : IntTy} {a b : Int} (ha : t.InRange a) (hb : t.InRange b) (h0 : b ≠ 0) :
    t.InRange (a.tmod b) := by
  have h1 : (a.tmod b).natAbs < b.natAbs := by
    rw [Int.natAbs_tmod]; exact Nat.mod_lt _ (by lia)
  by_cases ha0 : 0 ≤ a
  · have h2 := Int.tmod_nonneg b ha0
    cases t <;> simp [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at ha hb ⊢ <;> lia
  · cases t <;> simp [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at ha hb ⊢ <;> lia

theorem fmod_inRange {t : IntTy} {a b : Int} (hb : t.InRange b) (h0 : b ≠ 0) :
    t.InRange (a.fmod b) := by
  rcases Int.lt_or_gt_of_ne h0 with hn | hp
  · have e : a.fmod b = -((-a).fmod (-b)) := by
      have := Int.neg_fmod_neg (-a) (-b); simp only [Int.neg_neg] at this; exact this
    have h1 := Int.fmod_nonneg_of_pos (-a) (show 0 < -b by lia)
    have h2 := Int.fmod_lt_of_pos (-a) (show 0 < -b by lia)
    rw [e]
    cases t <;> simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hb ⊢ <;>
      simp at hb ⊢ <;> lia
  · have h1 := Int.fmod_nonneg_of_pos a hp
    have h2 := Int.fmod_lt_of_pos a hp
    cases t <;> simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at hb ⊢ <;>
      simp at hb ⊢ <;> lia

theorem symUnary_sound (t : IntTy) (op : Int → Int) (P : Prim)
    (hP : ∀ a h, P [.int t a] h = some (.int t (t.wrap (op a)), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symUnary t op vs st).run K) : SymOk c st env K (P ws h) := by
  unfold symUnary at H
  split at H
  · rename_i s a hs
    obtain rfl := sameTy_one hs
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv ha
    rw [hP, IntTy.wrap_eq_self H.1]
    exact SymOk.pure hR (.int H.1) H.2
  · exact H.elim

theorem symWrapUnary_sound (t : IntTy) (op : Int → Int) (P : Prim)
    (hP : ∀ a h, P [.int t a] h = some (.int t (t.wrap (op a)), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symWrapUnary t op vs st).run K) : SymOk c st env K (P ws h) := by
  unfold symWrapUnary at H
  split at H
  · rename_i s a hs
    obtain rfl := sameTy_one hs
    obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv ha
    rw [hP]
    exact SymOk.pure hR (.int (IntTy.wrap_inRange _ _)) H
  · exact H.elim

theorem symWrap_sound (t : IntTy) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symWrap t vs st).run K) : SymOk c st env K (Prim.wrapTo t ws h) := by
  unfold symWrap at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv ha
    exact SymOk.pure hR (.int (IntTy.wrap_inRange t _)) H
  · exact H.elim

theorem max_lt_two_pow (t : IntTy) : t.max < 2 ^ t.bits := by
  cases t <;> decide

theorem count_agrees_of_le {u t : IntTy} (b : Int) (le : u.bits ≤ t.bits) :
    (unsignedOf u b < t.bits ↔ unsignedOf u b % 2 ^ t.bits < t.bits) := by
  have pos : 0 < (2 : Int) ^ u.bits := Int.pow_pos (by decide)
  have cast : ((b % 2 ^ u.bits).toNat : Int) < ((2 ^ u.bits : Nat) : Int) := by
    rw [Int.toNat_of_nonneg (Int.emod_nonneg b (Int.ne_of_gt pos)), Int.natCast_pow]
    exact Int.emod_lt_of_pos b pos
  have lt : unsignedOf u b < 2 ^ t.bits :=
    Nat.lt_of_lt_of_le (Int.ofNat_lt.mp cast) (Nat.pow_le_pow_right (by decide) le)
  rw [Nat.mod_eq_of_lt lt]

theorem count_agrees_of_fits {u t : IntTy} {b : Int} (range : u.InRange b)
    (fits : 0 ≤ b ∧ (b < t.bits ∨ t.bits ≤ b % 2 ^ t.bits)) :
    (unsignedOf u b < t.bits ↔ unsignedOf u b % 2 ^ t.bits < t.bits) := by
  have below : b < 2 ^ u.bits := Int.lt_of_le_of_lt range.2 (max_lt_two_pow u)
  have toNat : unsignedOf u b = b.toNat := by
    unfold unsignedOf
    rw [Int.emod_eq_of_lt fits.1 below]
  have small : (t.bits : Int) < 2 ^ t.bits := by
    have := Int.ofNat_lt.mpr (Nat.lt_two_pow_self (n := t.bits))
    rwa [Int.natCast_pow] at this
  have whole : b.toNat < t.bits ↔ b < (t.bits : Int) := by
    rw [← Int.ofNat_lt, Int.toNat_of_nonneg fits.1]
  have part : b.toNat % 2 ^ t.bits < t.bits ↔ b % 2 ^ t.bits < (t.bits : Int) := by
    rw [← Int.ofNat_lt, Int.natCast_emod, Int.toNat_of_nonneg fits.1, Int.natCast_pow]
    rfl
  rw [toNat, whole, part]
  constructor
  · intro lt
    rw [Int.emod_eq_of_lt fits.1 (Int.lt_trans lt small)]
    exact lt
  · intro lt
    rcases fits.2 with fit | fit
    · exact fit
    · exact absurd lt (Int.not_lt.mpr fit)

theorem intBits_eq (t : IntTy) : intBits t = t.bits := by
  cases t <;> rfl

theorem symBit2_sound (o : BitOp) (t : IntTy) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symBit2 o t vs st).run K) : SymOk c st env K (Prim.bit2 o t ws h) := by
  unfold symBit2 at H
  split at H
  · obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv ha
    obtain ⟨rfl, range⟩ := Enc.int_inv hb
    split at H
    · rename_i narrow
      have le := Nat.le_of_ble_eq_true narrow
      rw [intBits_eq, intBits_eq] at le
      rw [Prim.bit2, ite_eq_left (count_agrees_of_le _ le)]
      exact SymOk.pure hR (.int (IntTy.wrap_inRange t _)) H
    · rw [Prim.bit2, ite_eq_left (count_agrees_of_fits range H.1)]
      exact SymOk.pure hR (.int (IntTy.wrap_inRange t _)) H.2
  · exact H.elim

theorem symBit1_sound (o : BitFn) (t : IntTy) (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws)
    (H : (symBit1 o t vs st).run K) : SymOk c st env K (Prim.bit1 o t ws h) := by
  unfold symBit1 at H
  split at H
  · obtain ⟨wa, rfl, ha⟩ := Encs.one hvs
    obtain ⟨rfl, -⟩ := Enc.int_inv ha
    exact SymOk.pure hR (.int (IntTy.wrap_inRange t _)) H
  · exact H.elim

theorem symDivLike_sound (t : IntTy) (op : Int → Int → Int) (P : Prim)
    (hP : ∀ a b h, b ≠ 0 ∧ t.InRange (op a b) → P [.int t a, .int t b] h = some (.int t (op a b), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symDivLike t op vs st).run K) :
    SymOk c st env K (P ws h) := by
  apply withIntPair_sound hvs H
  intro a b _ _ ok
  rw [hP _ _ _ ok.1]
  exact SymOk.pure hR (.int ok.1.2) ok.2

theorem symRemLike_sound (t : IntTy) (op : Int → Int → Int) (P : Prim)
    (hP : ∀ a b h, b ≠ 0 → P [.int t a, .int t b] h = some (.int t (op a b), h))
    (hr : ∀ a b, t.InRange a → t.InRange b → b ≠ 0 → t.InRange (op a b))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symRemLike t op vs st).run K) :
    SymOk c st env K (P ws h) := by
  apply withIntPair_sound hvs H
  intro a b ia ib ok
  rw [hP _ _ _ ok.1]
  exact SymOk.pure hR (.int (hr a b ia ib ok.1)) ok.2

theorem symExact_sound (t : IntTy) (op : Int → Int → Int) (P : Prim)
    (hP : ∀ a b h, P [.int t a, .int t b] h = some (.int t (op a b), h))
    (hr : ∀ a b, t.InRange a → t.InRange b → t.InRange (op a b))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symExact t op vs st).run K) :
    SymOk c st env K (P ws h) := by
  apply withIntPair_sound hvs H
  intro a b ia ib ok
  rw [hP]
  exact SymOk.pure hR (.int (hr a b ia ib)) ok

theorem toInt?_enc {objs : List SObj} {a : SVal} {w : Value} {x : Int} (H : a.toInt? = some x)
    (He : SVal.Enc objs a w) : (∃ s, w = .int s x) ∨ w = .big x := by
  cases a <;> simp only [SVal.toInt?] at H <;> try (cases H; done)
  · obtain rfl := Option.some.inj H; exact Or.inl ⟨_, (Enc.int_inv He).1⟩
  · obtain rfl := Option.some.inj H; exact Or.inr (Enc.big_inv He)

theorem symCmp_sound (rel : Int → Int → Prop) (P : Prim)
    (hP : ∀ wa wb x y h, ((∃ s, wa = .int s x) ∨ wa = .big x) → ((∃ s, wb = .int s y) ∨ wb = .big y) →
      ∃ b, P [wa, wb] h = some (.bool b, h) ∧ (b = true ↔ rel x y))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symCmp rel vs st).run K) :
    SymOk c st env K (P ws h) := by
  unfold symCmp at H
  split at H
  · split at H
    · rename_i x y hx hy
      obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
      obtain ⟨b, e, hb'⟩ := hP wa wb x y h (toInt?_enc hx ha) (toInt?_enc hy hb)
      rw [e]
      exact SymOk.pure hR (.prop hb') H
    · exact H.elim
  · exact H.elim

theorem cmp_cases {P : Prim} {rel : Int → Int → Prop} [DecidableRel rel]
    (h1 : ∀ s₁ s₂ x y h, P [.int s₁ x, .int s₂ y] h = some (.bool (decide (rel x y)), h))
    (h2 : ∀ s₁ x y h, P [.int s₁ x, .big y] h = some (.bool (decide (rel x y)), h))
    (h3 : ∀ s₂ x y h, P [.big x, .int s₂ y] h = some (.bool (decide (rel x y)), h))
    (h4 : ∀ x y h, P [.big x, .big y] h = some (.bool (decide (rel x y)), h)) :
    ∀ wa wb x y h, ((∃ s, wa = .int s x) ∨ wa = .big x) → ((∃ s, wb = .int s y) ∨ wb = .big y) →
      ∃ b, P [wa, wb] h = some (.bool b, h) ∧ (b = true ↔ rel x y) := by
  intro wa wb x y h ha hb
  refine ⟨decide (rel x y), ?_, decide_eq_true_iff⟩
  rcases ha with ⟨s, rfl⟩ | rfl <;> rcases hb with ⟨s', rfl⟩ | rfl
  · exact h1 ..
  · exact h2 ..
  · exact h3 ..
  · exact h4 ..

def bigArgsV : List Value → Option (Int × Int)
  | [.int _ a, .big b] => some (a, b)
  | [.big a, .int _ b] => some (a, b)
  | [.big a, .big b] => some (a, b)
  | _ => none

theorem bigArgs_enc {objs : List SObj} {vs : List SVal} {ws : List Value} {a b : Int}
    (H : bigArgs vs = some (a, b)) (hvs : SVal.Encs objs vs ws) : bigArgsV ws = some (a, b) := by
  unfold bigArgs at H
  split at H <;> (try cases H) <;> obtain ⟨wa, wb, rfl, ha, hb⟩ := Encs.two hvs
  · obtain ⟨rfl, -⟩ := Enc.int_inv ha; rw [Enc.big_inv hb]; rfl
  · obtain ⟨rfl, -⟩ := Enc.int_inv hb; rw [Enc.big_inv ha]; rfl
  · rw [Enc.big_inv ha, Enc.big_inv hb]; rfl

theorem bigArgsV_cases {ws : List Value} {a b : Int} (H : bigArgsV ws = some (a, b)) :
    (∃ s, ws = [.int s a, .big b]) ∨ (∃ s, ws = [.big a, .int s b]) ∨ ws = [.big a, .big b] := by
  unfold bigArgsV at H
  split at H <;> simp only [Option.some.injEq, Prod.mk.injEq, reduceCtorEq] at H
  · obtain ⟨rfl, rfl⟩ := H; exact Or.inl ⟨_, rfl⟩
  · obtain ⟨rfl, rfl⟩ := H; exact Or.inr (Or.inl ⟨_, rfl⟩)
  · obtain ⟨rfl, rfl⟩ := H; exact Or.inr (Or.inr rfl)

theorem symBig_sound (op : Int → Int → Int) (P : Prim)
    (hP : ∀ ws a b h, bigArgsV ws = some (a, b) → P ws h = some (.big (op a b), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symBig op vs st).run K) :
    SymOk c st env K (P ws h) := by
  unfold symBig at H
  split at H
  · rename_i a b e
    rw [hP ws a b h (bigArgs_enc e hvs)]
    exact SymOk.pure hR .big H
  · exact H.elim

theorem symBigDiv_sound (op : Int → Int → Int) (P : Prim)
    (hP : ∀ ws a b h, bigArgsV ws = some (a, b) → b ≠ 0 → P ws h = some (.big (op a b), h))
    (hR : St.Rep c st env h) (hvs : SVal.Encs st.objs vs ws) (H : (symBigDiv op vs st).run K) :
    SymOk c st env K (P ws h) := by
  unfold symBigDiv at H
  split at H
  · rename_i a b e
    rw [hP ws a b h (bigArgs_enc e hvs) H.1]
    exact SymOk.pure hR .big H.2
  · exact H.elim

end Vjl.Logic
