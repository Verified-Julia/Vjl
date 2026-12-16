/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Float64

namespace Vjl.Binary64

theorem magnitude_lt (x : Binary64) : x.magnitude < signMask :=
  Nat.mod_lt _ (by decide)

theorem exponent_lt (x : Binary64) : x.exponent < 2048 :=
  (Nat.div_lt_iff_lt_mul (by decide : 0 < fractionSize)).mpr x.magnitude_lt

theorem significand_lt (x : Binary64) : x.significand < 2 * fractionSize := by
  have frac : x.fraction < fractionSize := Nat.mod_lt _ (by decide)
  simp only [significand]
  split <;> lia

theorem scale_bounds (x : Binary64) : -1074 ≤ x.scale ∧ x.scale ≤ 972 := by
  have high : max 1 x.exponent ≤ 2047 := Nat.max_le.mpr ⟨by decide, by have := x.exponent_lt; lia⟩
  have low := Nat.le_max_left 1 x.exponent
  simp only [scale]
  constructor <;> lia

theorem finite_fields {x : Binary64} (hf : x.isFinite = true) :
    x.isNaN = false ∧ x.isInf = false ∧ x.exponent ≤ 2046 := by
  have regular : x.exponent ≠ 2047 := by simpa [isFinite] using hf
  have exp := x.exponent_lt
  refine ⟨by simp [isNaN, regular], ?_, by lia⟩
  simp only [isInf, beq_eq_false_iff_ne]
  intro h
  apply regular
  simp [exponent, h, fractionSize]

theorem decompose_of_finite {x : Binary64} (hf : x.isFinite = true) :
    x.decompose = ((x.significand : Int), x.scale, if x.sign then -1 else 1) := by
  obtain ⟨hn, hi, _⟩ := finite_fields hf
  simp [decompose, hn, hi]

private theorem word_size : UInt64.size = signMask + signMask := by decide

theorem pack_fields (negative : Bool) {m : Nat} (fits : m < signMask) :
    (pack negative m).magnitude = m ∧ (pack negative m).sign = negative := by
  have fitsWord : m < UInt64.size := Nat.lt_trans fits (by decide)
  have withSign : signMask + m < UInt64.size := word_size ▸ Nat.add_lt_add_left fits _
  cases negative <;> simp [pack, ofBits, magnitude, sign, Nat.mod_eq_of_lt fitsWord,
    Nat.mod_eq_of_lt withSign, Nat.mod_eq_of_lt fits, Nat.not_le.mpr fits]

theorem pack_sign_magnitude (x : Binary64) : pack x.sign x.magnitude = x := by
  apply congrArg Binary64.mk
  by_cases high : signMask ≤ x.toBits.toNat
  · have word : x.toBits.toNat < UInt64.size := x.toBits.toNat_lt
    rw [word_size] at word
    have rest : x.toBits.toNat - signMask < signMask := Nat.sub_lt_left_of_lt_add high word
    simp [sign, high, magnitude, Nat.mod_eq_sub_mod high, Nat.mod_eq_of_lt rest,
      Nat.add_sub_of_le high]
  · simp [sign, high, magnitude, Nat.mod_eq_of_lt (Nat.lt_of_not_ge high)]

theorem eq_zero_of_isZero {x : Binary64} (hz : x.isZero = true) : x = zero x.sign := by
  have hm : x.magnitude = 0 := by simpa [isZero] using hz
  calc x = pack x.sign x.magnitude := x.pack_sign_magnitude.symm
       _ = zero x.sign := by rw [hm]; rfl

@[simp] theorem isequal_self (x : Binary64) : x.isequal x = true := by
  simp [isequal]

theorem eq_of_isequal_of_notNaN {x y : Binary64} (e : x.isequal y = true)
    (finiteOrInf : y.isNaN = false) : x = y := by
  have bits : x.toBits = y.toBits := by simpa [isequal, finiteOrInf] using e
  exact congrArg Binary64.mk bits

theorem negative_iff_sign {x : Binary64} (hn : x.isNaN = false) :
    (x.less (zero false) = true ∨ x.isequal (zero true) = true) ↔ x.sign = true := by
  have nan0 : (zero false).isNaN = false := by decide
  have sign0 : (zero false).sign = false := by decide
  have mag0 : (zero false).magnitude = 0 := by decide
  constructor
  · rintro (hl | hz)
    · cases hs : x.sign <;> simp_all [less]
    · rw [eq_of_isequal_of_notNaN hz (by decide)]; decide
  · intro hs
    by_cases hz : x.isZero = true
    · right
      rw [eq_zero_of_isZero hz, hs, isequal_self]
    · left
      simp [less, hn, nan0, hz, hs, sign0]

@[simp] theorem neg_neg (x : Binary64) : x.neg.neg = x := by
  cases x
  simp [neg, ofBits, UInt64.xor_assoc]

@[simp] theorem abs_less_zero (x : Binary64) : x.abs.less (zero false) = false := by
  have size : x.magnitude < signMask := Nat.mod_lt _ (by decide)
  have fits : x.magnitude < UInt64.size := Nat.lt_trans size (by decide)
  have sign : x.abs.sign = false := by
    simp [Binary64.sign, abs, ofBits, Nat.mod_eq_of_lt fits, Nat.not_le.mpr size]
  have zeroSign : (zero false).sign = false := by decide
  have zeroMag : (zero false).magnitude = 0 := by decide
  simp [less, sign, zeroSign, zeroMag]

end Vjl.Binary64
