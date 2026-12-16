/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Lemmas
import Vjl.Model.Prim

namespace Vjl

theorem two_pow_pos (k : Nat) : (0 : Int) < 2 ^ k := Int.pow_pos (by decide)

theorem one_le_two_pow (k : Nat) : (1 : Int) ≤ 2 ^ k := two_pow_pos k

theorem two_pow_le_two_pow {a b : Nat} (h : a ≤ b) : (2 : Int) ^ a ≤ 2 ^ b := by
  have e := Int.ofNat_le.mpr (Nat.pow_le_pow_right (by decide : 2 > 0) h)
  rwa [Int.natCast_pow, Int.natCast_pow] at e

theorem two_pow_lt_two_pow {a b : Nat} (h : a < b) : (2 : Int) ^ a < 2 ^ b := by
  have e := Int.ofNat_lt.mpr (Nat.pow_lt_pow_right (by decide : 1 < 2) h)
  rwa [Int.natCast_pow, Int.natCast_pow] at e

theorem two_pow_toNat_le {a : Int} {b : Nat} (h : a ≤ b) : (2 : Int) ^ a.toNat ≤ 2 ^ b :=
  two_pow_le_two_pow (by lia)

theorem two_pow_toNat_succ {a : Int} (h : 0 ≤ a) : (2 : Int) ^ (a + 1).toNat = 2 * 2 ^ a.toNat := by
  rw [show (a + 1).toNat = a.toNat + 1 by lia, Int.pow_succ, Int.mul_comm]

theorem emod_two_pow_bounds (x : Int) (k : Nat) : 0 ≤ x % 2 ^ k ∧ x % 2 ^ k < 2 ^ k :=
  ⟨Int.emod_nonneg _ (Int.ne_of_gt (two_pow_pos k)), Int.emod_lt_of_pos _ (two_pow_pos k)⟩

theorem ediv_two_pow_bounds {x : Int} (h : 0 ≤ x) (k : Nat) : 0 ≤ x / 2 ^ k ∧ x / 2 ^ k ≤ x :=
  ⟨Int.ediv_nonneg h (Int.le_of_lt (two_pow_pos k)), Int.ediv_le_self _ h⟩

end Vjl

namespace Vjl.IntTy

def word (t : IntTy) (a : Int) : BitVec t.bits := BitVec.ofInt t.bits a

def readWord (t : IntTy) (w : BitVec t.bits) : Int := if t.signed then w.toInt else w.toNat

theorem word_toNat (t : IntTy) (x : Int) : (t.word x).toNat = unsignedOf t x := by
  simp [word, unsignedOf, Int.natCast_pow]

@[simp] theorem word_wrap (t : IntTy) (x : Int) : t.word (t.wrap x) = t.word x := by
  apply BitVec.eq_of_toNat_eq
  simp [word, wrap, Int.natCast_pow, Int.sub_add_cancel]

@[simp] theorem word_readWord (t : IntTy) (w : BitVec t.bits) : t.word (t.readWord w) = w := by
  simp only [word, readWord]
  split <;> simp

theorem readWord_eq_wrap (t : IntTy) (w : BitVec t.bits) : t.readWord w = t.wrap w.toNat := by
  have bound := w.isLt
  cases t <;> simp [readWord, signed, BitVec.toInt_eq_toNat_cond, wrap, min, bits] at * <;> first | (split <;> lia) | lia

theorem readWord_word (t : IntTy) (x : Int) : t.readWord (t.word x) = t.wrap x := by
  rw [readWord_eq_wrap, word_toNat]
  unfold unsignedOf wrap
  have pos : 0 < (2 : Int)^t.bits := Int.pow_pos (by decide)
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt pos)), Int.emod_sub_emod]

@[simp] theorem readWord_word_of_range {t : IntTy} {x : Int} (h : t.InRange x) : t.readWord (t.word x) = x :=
  (readWord_word t x).trans (wrap_eq_self h)

theorem wrap_unsigned {t : IntTy} (h : t.signed = false) (x : Int) : t.wrap x = x % 2 ^ t.bits := by
  simp [wrap, min, h]

def width (t : IntTy) : Nat := if t.signed then t.bits - 1 else t.bits

theorem width_i8 : IntTy.i8.width = 7 := rfl
theorem width_i16 : IntTy.i16.width = 15 := rfl
theorem width_i32 : IntTy.i32.width = 31 := rfl
theorem width_i64 : IntTy.i64.width = 63 := rfl
theorem width_i128 : IntTy.i128.width = 127 := rfl
theorem width_u8 : IntTy.u8.width = 8 := rfl
theorem width_u16 : IntTy.u16.width = 16 := rfl
theorem width_u32 : IntTy.u32.width = 32 := rfl
theorem width_u64 : IntTy.u64.width = 64 := rfl
theorem width_u128 : IntTy.u128.width = 128 := rfl

attribute [grind norm] width_i8 width_i16 width_i32 width_i64 width_i128 width_u8 width_u16 width_u32 width_u64
  width_u128

theorem width_le_bits (t : IntTy) : t.width ≤ t.bits := by cases t <;> decide

theorem width_unsigned {t : IntTy} (h : t.signed = false) : t.width = t.bits := by simp [width, h]

theorem max_eq_width (t : IntTy) : t.max = 2 ^ t.width - 1 := by cases t <;> decide

theorem min_nonpos (t : IntTy) : t.min ≤ 0 := by cases t <;> decide

theorem max_nonneg (t : IntTy) : 0 ≤ t.max := by cases t <;> decide

theorem max_lt_two_pow_bits (t : IntTy) : t.max < 2 ^ t.bits := by cases t <;> decide

theorem inRange_of_lt_width {t : IntTy} {x : Int} (h0 : 0 ≤ x) (h1 : x < 2 ^ t.width) : t.InRange x :=
  ⟨Int.le_trans (min_nonpos t) h0, by rw [max_eq_width]; lia⟩

theorem inRange_two_pow {t : IntTy} {k : Nat} (h : k < t.width) : t.InRange (2 ^ k) :=
  inRange_of_lt_width (Int.le_of_lt (two_pow_pos k)) (two_pow_lt_two_pow h)

theorem inRange_two_pow_sub_one {t : IntTy} {k : Nat} (h : k ≤ t.width) : t.InRange (2 ^ k - 1) := by
  have := one_le_two_pow k
  have := two_pow_le_two_pow h
  exact inRange_of_lt_width (by lia) (by lia)

theorem toNat_lt_two_pow_width {t : IntTy} {x : Int} (h0 : 0 ≤ x) (h1 : x ≤ t.max) : x.toNat < 2 ^ t.width := by
  have := max_eq_width t
  have e : ((2 ^ t.width : Nat) : Int) = 2 ^ t.width := Int.natCast_pow 2 t.width
  lia

theorem unsignedOf_of_lt {t : IntTy} {a : Int} (h0 : 0 ≤ a) (h1 : a < 2 ^ t.bits) : unsignedOf t a = a.toNat := by
  unfold unsignedOf
  rw [Int.emod_eq_of_lt h0 h1]

theorem unsignedOf_of_le_max {t : IntTy} {a : Int} (h0 : 0 ≤ a) (h1 : a ≤ t.max) : unsignedOf t a = a.toNat :=
  unsignedOf_of_lt h0 (Int.lt_of_le_of_lt h1 (max_lt_two_pow_bits t))

end Vjl.IntTy

namespace Vjl.BitOp

theorem and_word (t : IntTy) (a b : Int) : t.wrap (apply t .and a b) = t.readWord (t.word a &&& t.word b) := by
  simp only [IntTy.readWord_eq_wrap, BitVec.toNat_and, IntTy.word_toNat, apply]

theorem or_word (t : IntTy) (a b : Int) : t.wrap (apply t .or a b) = t.readWord (t.word a ||| t.word b) := by
  simp only [IntTy.readWord_eq_wrap, BitVec.toNat_or, IntTy.word_toNat, apply]

theorem xor_word (t : IntTy) (a b : Int) : t.wrap (apply t .xor a b) = t.readWord (t.word a ^^^ t.word b) := by
  simp only [IntTy.readWord_eq_wrap, BitVec.toNat_xor, IntTy.word_toNat, apply]

theorem shl_word (t : IntTy) (a n : Int) (count : 0 ≤ n ∧ n < t.bits) :
    t.wrap (apply t .shl a n) = t.readWord (t.word a <<< n.toNat) := by
  rw [apply, ite_eq_left count, ← IntTy.readWord_word, BitVec.shiftLeft_eq_mul_twoPow]
  apply congrArg t.readWord
  change BitVec.ofInt t.bits (a * 2^n.toNat) = _
  rw [BitVec.ofInt_mul]
  congr 1
  apply BitVec.eq_of_toNat_eq
  have cast : ((2^n.toNat : Nat) : Int) = 2^n.toNat := by rw [Int.natCast_pow]; rfl
  rw [BitVec.toNat_twoPow, ← cast, BitVec.ofInt_natCast, BitVec.toNat_ofNat]

theorem lshr_word (t : IntTy) (a n : Int) (count : 0 ≤ n ∧ n < t.bits) :
    t.wrap (apply t .lshr a n) = t.readWord (t.word a >>> n.toNat) := by
  rw [apply, ite_eq_left count, IntTy.readWord_eq_wrap, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, IntTy.word_toNat]

theorem ashr_word {t : IntTy} {a n : Int} (signed : t.signed = true) (value : t.InRange a)
    (count : 0 ≤ n ∧ n < t.bits) : t.wrap (apply t .ashr a n) = t.readWord ((t.word a).sshiftRight n.toNat) := by
  have integer : (t.word a).toInt = a := by simpa [IntTy.readWord, signed] using IntTy.readWord_word_of_range value
  rw [apply, ite_eq_left count, ← IntTy.readWord_word, BitVec.sshiftRight, integer, Int.shiftRight_eq_div_pow]
  rfl

theorem shl_saturated (t : IntTy) (a n : Int) (outside : ¬(0 ≤ n ∧ n < t.bits)) :
    t.wrap (apply t .shl a n) = 0 := by simp [apply, outside, IntTy.wrap_zero]

theorem lshr_saturated (t : IntTy) (a n : Int) (outside : ¬(0 ≤ n ∧ n < t.bits)) :
    t.wrap (apply t .lshr a n) = 0 := by simp [apply, outside, IntTy.wrap_zero]

theorem ashr_saturated {t : IntTy} (signed : t.signed = true) (a n : Int) (outside : ¬(0 ≤ n ∧ n < t.bits)) :
    t.wrap (apply t .ashr a n) = if a < 0 then -1 else 0 := by
  rw [apply, ite_eq_right outside]
  split
  · apply IntTy.wrap_eq_self
    cases t <;> first | decide | contradiction
  · exact IntTy.wrap_zero t

@[vjl_simp] theorem and_one (t : IntTy) (a : Int) : t.wrap (apply t .and a 1) = a % 2 := by
  have mask : unsignedOf t 1 = 1 := by cases t <;> decide
  have even : (2 : Int) ∣ 2 ^ t.bits := by cases t <;> decide
  have positive : (0 : Int) < 2 ^ t.bits := Int.pow_pos (by decide)
  have low : ((unsignedOf t a % 2 : Nat) : Int) = a % 2 := by
    change ((↑((a % (2 : Int)^t.bits).toNat % (2 : Nat)) : Int)) = _
    rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt positive))]
    exact Int.emod_emod_of_dvd a even
  simp only [apply, mask, Nat.and_one_is_mod, low]
  apply IntTy.wrap_eq_self
  have zero : t.min ≤ 0 := by cases t <;> decide
  have one : 1 ≤ t.max := by cases t <;> decide
  exact ⟨Int.le_trans zero (Int.emod_nonneg _ (by decide)), by have := Int.emod_lt_of_pos a (by decide : (0 : Int) < 2); lia⟩

@[vjl_simp] theorem xor_twice {t : IntTy} {a : Int} (b : Int) (h : t.InRange a) :
    t.wrap (apply t .xor (t.wrap (apply t .xor a b)) b) = a := by
  simp only [xor_word, IntTy.word_readWord, BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  exact IntTy.readWord_word_of_range h

theorem wrap_and_range (t : IntTy) (a c : Int) (h0 : 0 ≤ c) (h1 : c ≤ t.max) :
    0 ≤ t.wrap (apply t .and a c) ∧ t.wrap (apply t .and a c) ≤ c := by
  have hmax : t.max < 2 ^ t.bits := by cases t <;> decide
  have hmin : t.min ≤ 0 := by cases t <;> decide
  have hc : ((unsignedOf t c : Nat) : Int) = c := by
    unfold unsignedOf
    rw [Int.emod_eq_of_lt h0 (by lia), Int.toNat_of_nonneg h0]
  have hle : ((unsignedOf t a &&& unsignedOf t c : Nat) : Int) ≤ c := by
    have h := Int.ofNat_le.mpr (Nat.and_le_right (n := unsignedOf t a) (m := unsignedOf t c))
    rw [hc] at h
    exact h
  have hr : t.InRange (apply t .and a c) := ⟨by simp only [apply]; lia, by simp only [apply]; lia⟩
  rw [IntTy.wrap_eq_self hr]
  simp only [apply]
  exact ⟨by lia, hle⟩

theorem wrap_and_nonneg (t : IntTy) (a c : Int) (h0 : 0 ≤ c) (h1 : c ≤ t.max) :
    0 ≤ t.wrap (apply t .and a c) :=
  (wrap_and_range t a c h0 h1).1

theorem and_nat {t : IntTy} {a b : Int} (ha0 : 0 ≤ a) (ha : a ≤ t.max) (hb0 : 0 ≤ b) (hb : b ≤ t.max) :
    t.wrap (apply t .and a b) = ((a.toNat &&& b.toNat : Nat) : Int) := by
  simp only [apply, IntTy.unsignedOf_of_le_max ha0 ha, IntTy.unsignedOf_of_le_max hb0 hb]
  have hle := Int.ofNat_le.mpr (Nat.and_le_right (n := a.toNat) (m := b.toNat))
  exact IntTy.wrap_eq_self ⟨Int.le_trans (IntTy.min_nonpos t) (Int.natCast_nonneg _), by lia⟩

theorem or_nat {t : IntTy} {a b : Int} (ha0 : 0 ≤ a) (ha : a ≤ t.max) (hb0 : 0 ≤ b) (hb : b ≤ t.max) :
    t.wrap (apply t .or a b) = ((a.toNat ||| b.toNat : Nat) : Int) := by
  simp only [apply, IntTy.unsignedOf_of_le_max ha0 ha, IntTy.unsignedOf_of_le_max hb0 hb]
  have hlt := Nat.or_lt_two_pow (IntTy.toNat_lt_two_pow_width ha0 ha) (IntTy.toNat_lt_two_pow_width hb0 hb)
  have e : ((2 ^ t.width : Nat) : Int) = 2 ^ t.width := Int.natCast_pow 2 t.width
  exact IntTy.wrap_eq_self (IntTy.inRange_of_lt_width (Int.natCast_nonneg _) (by lia))

theorem xor_nat {t : IntTy} {a b : Int} (ha0 : 0 ≤ a) (ha : a ≤ t.max) (hb0 : 0 ≤ b) (hb : b ≤ t.max) :
    t.wrap (apply t .xor a b) = ((a.toNat ^^^ b.toNat : Nat) : Int) := by
  simp only [apply, IntTy.unsignedOf_of_le_max ha0 ha, IntTy.unsignedOf_of_le_max hb0 hb]
  have hlt := Nat.xor_lt_two_pow (IntTy.toNat_lt_two_pow_width ha0 ha) (IntTy.toNat_lt_two_pow_width hb0 hb)
  have e : ((2 ^ t.width : Nat) : Int) = 2 ^ t.width := Int.natCast_pow 2 t.width
  exact IntTy.wrap_eq_self (IntTy.inRange_of_lt_width (Int.natCast_nonneg _) (by lia))

theorem and_two_pow_sub_one {t : IntTy} (a : Int) {k : Nat} (hk : k ≤ t.width) :
    t.wrap (apply t .and a (2 ^ k - 1)) = a % 2 ^ k := by
  have hb : k ≤ t.bits := Nat.le_trans hk (IntTy.width_le_bits t)
  have p1 := one_le_two_pow k
  have p2 := two_pow_le_two_pow hb
  have p3 := two_pow_le_two_pow hk
  have pk : ((2 ^ k : Nat) : Int) = 2 ^ k := Int.natCast_pow 2 k
  have hmask : unsignedOf t (2 ^ k - 1) = 2 ^ k - 1 := by
    rw [IntTy.unsignedOf_of_lt (by lia) (by lia)]
    lia
  have hdvd : (2 : Int) ^ k ∣ 2 ^ t.bits := by
    have d := Int.natCast_dvd_natCast.mpr (Nat.pow_dvd_pow 2 hb)
    rwa [Int.natCast_pow, Int.natCast_pow] at d
  have hpos := two_pow_pos t.bits
  simp only [apply, hmask, Nat.and_two_pow_sub_one_eq_mod]
  unfold unsignedOf
  rw [Int.natCast_emod, Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.ne_of_gt hpos)), pk,
    Int.emod_emod_of_dvd _ hdvd]
  have r := emod_two_pow_bounds a k
  exact IntTy.wrap_eq_self (IntTy.inRange_of_lt_width r.1 (by lia))

theorem and_mask {t : IntTy} (a : Int) {k : Nat} {m : Int} (hm : m = 2 ^ k - 1) (hk : k ≤ t.width) :
    t.wrap (apply t .and a m) = a % 2 ^ k := by
  rw [hm, and_two_pow_sub_one a hk]

theorem lshr_eq {t : IntTy} {a n : Int} (h0 : 0 ≤ a) (h1 : a ≤ t.max) (count : 0 ≤ n ∧ n < t.bits) :
    t.wrap (apply t .lshr a n) = a / 2 ^ n.toNat := by
  rw [apply, ite_eq_left count, IntTy.unsignedOf_of_le_max h0 h1, Int.natCast_ediv, Int.toNat_of_nonneg h0,
    Int.natCast_pow]
  have r := ediv_two_pow_bounds h0 n.toNat
  exact IntTy.wrap_eq_self ⟨Int.le_trans (IntTy.min_nonpos t) r.1, Int.le_trans r.2 h1⟩

theorem ashr_eq {t : IntTy} {a n : Int} (ha : t.InRange a) (count : 0 ≤ n ∧ n < t.bits) :
    t.wrap (apply t .ashr a n) = a / 2 ^ n.toNat := by
  rw [apply, ite_eq_left count]
  apply IntTy.wrap_eq_self
  have hp := two_pow_pos n.toNat
  by_cases h : 0 ≤ a
  · have r := ediv_two_pow_bounds h n.toNat
    exact ⟨Int.le_trans (IntTy.min_nonpos t) r.1, Int.le_trans r.2 ha.2⟩
  · have lo : a ≤ a / 2 ^ n.toNat := Int.le_ediv_of_mul_le hp (by
      have := one_le_two_pow n.toNat
      have : a * 2 ^ n.toNat ≤ a * 1 := Int.mul_le_mul_of_nonpos_left (by lia) this
      lia)
    have hi : a / 2 ^ n.toNat ≤ 0 := Int.ediv_le_of_le_mul hp (by lia)
    have := IntTy.max_nonneg t
    exact ⟨Int.le_trans ha.1 lo, by lia⟩

theorem shl_eq_wrap {t : IntTy} (a : Int) {n : Int} (count : 0 ≤ n ∧ n < t.bits) :
    t.wrap (apply t .shl a n) = t.wrap (a * 2 ^ n.toNat) := by
  rw [apply, ite_eq_left count]

theorem shl_eq {t : IntTy} {a n : Int} (count : 0 ≤ n ∧ n < t.bits) (hr : t.InRange (a * 2 ^ n.toNat)) :
    t.wrap (apply t .shl a n) = a * 2 ^ n.toNat := by
  rw [shl_eq_wrap a count, IntTy.wrap_eq_self hr]

theorem shl_one {t : IntTy} {n : Int} (h0 : 0 ≤ n) (h1 : n < t.width) : t.wrap (apply t .shl 1 n) = 2 ^ n.toNat := by
  have hw := IntTy.width_le_bits t
  rw [shl_eq ⟨h0, by lia⟩ (by rw [Int.one_mul]; exact IntTy.inRange_two_pow (by lia)), Int.one_mul]

theorem or_eq_add {t : IntTy} {x y : Int} {k : Nat} (hx : 0 ≤ x) (hxk : x % 2 ^ k = 0) (hy : 0 ≤ y)
    (hyk : y < 2 ^ k) (hr : x + y ≤ t.max) : t.wrap (apply t .or x y) = x + y := by
  rw [or_nat hx (by lia) hy (by lia)]
  have pk : ((2 ^ k : Nat) : Int) = 2 ^ k := Int.natCast_pow 2 k
  have hyN : y.toNat < 2 ^ k := by lia
  have hxN : x.toNat % 2 ^ k = 0 := by
    have e : ((x.toNat % 2 ^ k : Nat) : Int) = x % 2 ^ k := by
      rw [Int.natCast_emod, Int.toNat_of_nonneg hx, pk]
    lia
  have hsplit : x.toNat = (x.toNat / 2 ^ k) <<< k := by
    rw [Nat.shiftLeft_eq, Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero hxN)]
  rw [hsplit, ← Nat.shiftLeft_add_eq_or_of_lt hyN, ← hsplit, Int.natCast_add, Int.toNat_of_nonneg hx,
    Int.toNat_of_nonneg hy]

end Vjl.BitOp

namespace Vjl.BitFn

theorem not_unsigned {t : IntTy} (hs : t.signed = false) {a : Int} (h0 : 0 ≤ a) (h1 : a ≤ t.max) :
    t.wrap (apply t .not a) = t.max - a := by
  have hm := IntTy.max_eq_width t
  rw [IntTy.width_unsigned hs] at hm
  have hp := two_pow_pos t.bits
  rw [apply, IntTy.wrap_unsigned hs, show -a - 1 = (2 ^ t.bits - 1 - a) + (-1) * 2 ^ t.bits by lia,
    Int.add_mul_emod_self_right, Int.emod_eq_of_lt (by lia) (by lia)]
  lia

theorem not_signed {t : IntTy} (hs : t.signed = true) {a : Int} (ha : t.InRange a) :
    t.wrap (apply t .not a) = -a - 1 := by
  have hmin : t.min = -t.max - 1 := by
    cases t <;> first | decide | exact absurd hs (by decide)
  rw [apply]
  exact IntTy.wrap_eq_self ⟨by have := ha.2; lia, by have := ha.1; lia⟩

theorem not_word (t : IntTy) (a : Int) : t.wrap (apply t .not a) = t.readWord (~~~(t.word a)) := by
  rw [apply, ← IntTy.readWord_word, BitVec.not_eq_neg_add]
  apply congrArg t.readWord
  change BitVec.ofInt t.bits (-a - 1) = _
  rw [Int.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.ofInt_neg]
  rfl

private theorem count_fits (t : IntTy) {c : Nat} (h : c ≤ t.bits) : t.InRange c := by
  have low : t.min ≤ 0 := by cases t <;> decide
  have upper : (t.bits : Int) ≤ t.max := by cases t <;> decide
  exact ⟨Int.le_trans low (Int.natCast_nonneg _), Int.le_trans (Int.ofNat_le.mpr h) upper⟩

private theorem onesIn_cpop {w : Nat} (x : BitVec w) : onesIn w x.toNat = x.cpop.toNat := by
  induction x using BitVec.concat_induction with
  | nil => rfl
  | concat x b ih =>
    rw [onesIn, BitVec.toNat_concat, BitVec.toNat_cpop_concat]
    cases b <;> simp [Nat.add_mod, ih, show (x.toNat * 2 + 1)/2 = x.toNat by lia]

theorem ones_word (t : IntTy) (a : Int) : t.wrap (apply t .ones a) = ((t.word a).cpop.toNat : Int) := by
  rw [apply, ← IntTy.word_toNat, onesIn_cpop]
  exact IntTy.wrap_eq_self (count_fits t (BitVec.toNat_cpop_le _))

private theorem lengthIn_bits {k u : Nat} (fits : u < 2 ^ k) :
    lengthIn k u = if u = 0 then 0 else u.log2 + 1 := by
  induction k generalizing u with
  | zero =>
    have hu : u = 0 := by simpa using fits
    simp [hu, lengthIn]
  | succ k ih =>
    have half : u/2 < 2^k := by rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2)]; simpa [Nat.pow_succ] using fits
    by_cases small : u < 2
    · have h : u = 0 ∨ u = 1 := by lia
      rcases h with rfl | rfl <;> simp [lengthIn, ih half, show Nat.log2 1 = 0 by decide]
    · have hn : u ≠ 0 := by lia
      have halfnz : u/2 ≠ 0 := by lia
      rw [lengthIn, ite_eq_right hn, ih half, ite_eq_right halfnz, ite_eq_right hn, Nat.log2_def u, ite_eq_left (by lia)]
      lia

theorem leading_word (t : IntTy) (a : Int) : t.wrap (apply t .leading a) =
    ((t.bits - (if (t.word a).toNat = 0 then 0 else (t.word a).toNat.log2 + 1) : Nat) : Int) := by
  rw [apply, ← IntTy.word_toNat, lengthIn_bits (t.word a).isLt]
  exact IntTy.wrap_eq_self (count_fits t (Nat.sub_le _ _))

private theorem trailing_le (k u : Nat) : trailingIn k u ≤ k := by
  induction k generalizing u with
  | zero => exact Nat.le_refl _
  | succ k ih => rw [trailingIn]; split <;> first | exact Nat.zero_le _ | have := ih (u/2); lia

private theorem le_trailing_iff {k j : Nat} (u : Nat) (width : j ≤ k) : j ≤ trailingIn k u ↔ 2^j ∣ u := by
  induction k generalizing j u with
  | zero =>
    have hj : j = 0 := by lia
    simp [hj, trailingIn]
  | succ k ih =>
    cases j with
    | zero => simp
    | succ j =>
      rw [trailingIn, Nat.pow_succ, Nat.mul_comm (2^j)]
      by_cases odd : u%2 = 1
      · have no : ¬2 ∣ u := fun h => by have := Nat.mod_eq_zero_of_dvd h; lia
        have nodvd : ¬2 * 2^j ∣ u := fun h => no (Nat.dvd_trans (Nat.dvd_mul_right 2 (2^j)) h)
        simp [odd, nodvd]
      · have even : 2 ∣ u := Nat.dvd_of_mod_eq_zero (by have := Nat.mod_lt u (by decide : 0 < 2); lia)
        rw [ite_eq_right odd, ← Nat.dvd_div_iff_mul_dvd even, ← ih (u/2) (by lia : j ≤ k)]
        lia

theorem trailing_word (t : IntTy) (a : Int) :
    t.wrap (apply t .trailing a) = (trailingIn t.bits (t.word a).toNat : Int) := by
  rw [apply, ← IntTy.word_toNat]
  exact IntTy.wrap_eq_self (count_fits t (trailing_le _ _))

theorem le_trailing_word {t : IntTy} (a : Int) {j : Nat} (width : j ≤ t.bits) :
    (j : Int) ≤ t.wrap (apply t .trailing a) ↔ 2^j ∣ (t.word a).toNat := by
  rw [trailing_word, Int.ofNat_le]
  exact le_trailing_iff _ width

theorem count_bounds (t : IntTy) (op : BitFn) (a : Int) (count : op ≠ .not) :
    0 ≤ t.wrap (apply t op a) ∧ t.wrap (apply t op a) ≤ t.bits := by
  cases op with
  | not => contradiction
  | ones => rw [ones_word]; exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (BitVec.toNat_cpop_le _)⟩
  | leading => rw [leading_word]; exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.sub_le _ _)⟩
  | trailing => rw [trailing_word]; exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (trailing_le _ _)⟩

theorem count_i64_bounds (t : IntTy) (op : BitFn) (count : op ≠ .not) (a : Int) :
    0 ≤ IntTy.i64.wrap (t.wrap (apply t op a)) ∧ IntTy.i64.wrap (t.wrap (apply t op a)) ≤ t.bits := by
  have fits := count_bounds t op a count
  have width : (t.bits : Int) ≤ IntTy.i64.max := by cases t <;> decide
  rw [IntTy.wrap_eq_self ⟨Int.le_trans (by decide) fits.1, Int.le_trans fits.2 width⟩]
  exact fits

end Vjl.BitFn
