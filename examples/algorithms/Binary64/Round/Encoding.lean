/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Binary64.Round.Model
import Vjl.Proof.Float64
import Mathlib.Data.Real.Basic

namespace Vjl.Binary64.Round

open Vjl

private theorem pack_value (negative : Bool) {code sig exp : Nat} (hc : code < signBit)
    (he : code / fraction = exp) (hm : (if exp = 0 then code % fraction else fraction + code % fraction) = sig) :
    (Binary64.pack negative code).toRat =
      (if negative then -1 else 1) * (sig : ℚ) * (2 : ℚ) ^ ((max 1 exp : Nat) - (1075 : Int)) := by
  let v := Binary64.pack negative code
  obtain ⟨mag, sign⟩ : v.magnitude = code ∧ v.sign = negative := Binary64.pack_fields negative hc
  have exponent : v.exponent = exp := by
    change v.magnitude / fraction = exp
    rwa [mag]
  have significand : v.significand = sig := by
    change (if v.exponent == 0 then v.magnitude % fraction else fraction + v.magnitude % fraction) = sig
    simpa only [exponent, mag, beq_iff_eq] using hm
  change (if v.sign then -1 else 1) * (v.significand : ℚ) * (2 : ℚ) ^ ((max 1 v.exponent : Nat) - (1075 : Int)) = _
  rw [sign, significand, exponent]

private theorem scale_value (sig place : Nat) :
    (sig : ℚ) * (2 : ℚ) ^ ((place : Int) - 1074) = (sig : ℚ) * 2 ^ place / 2 ^ (1074 : Nat) := by
  rw [zpow_sub₀ (by norm_num : (2 : ℚ) ≠ 0)]
  have pos : (2 : ℚ) ^ (1074 : Int) = 2 ^ (1074 : Nat) := zpow_natCast _ _
  rw [pos, zpow_natCast, mul_div_assoc]

theorem encoded_value (negative : Bool) {e m : Nat} (he : e ≤ 2045) (hm : m ≤ 2 * fraction)
    (normal : e = 0 ∨ fraction ≤ m) (finite : e * fraction + m < 2047 * fraction) :
    let f := Binary64.pack negative (e * fraction + m)
    f.isFinite = true ∧ f.isNaN = false ∧ f.sign = negative ∧
      f.toRat = (if negative then -1 else 1) * ((m : ℚ) * 2 ^ e / 2 ^ (1074 : Nat)) := by
  set code := e * fraction + m
  have bound : code < signBit := finite.trans (by decide)
  obtain ⟨mag, sign⟩ := Binary64.pack_fields negative bound
  have exp_lt : (Binary64.pack negative code).exponent < 2047 := by
    change (Binary64.pack negative code).magnitude / fraction < 2047
    rw [mag]
    exact (Nat.div_lt_iff_lt_mul (by decide : 0 < fraction)).mpr finite
  have finite' : (Binary64.pack negative code).isFinite = true := bne_iff_ne.mpr exp_lt.ne
  have nan' : (Binary64.pack negative code).isNaN = false := by
    change (_ == 2047 && _) = false
    simp only [beq_eq_false_iff_ne.mpr exp_lt.ne, Bool.false_and]
  refine ⟨finite', nan', sign, ?_⟩
  by_cases small : m < fraction
  · have ez : e = 0 := normal.resolve_right (Nat.not_le.mpr small)
    subst e
    have div : m / fraction = 0 := Nat.div_eq_of_lt small
    have frac : m % fraction = m := Nat.mod_eq_of_lt small
    have h := pack_value negative (code := m) (sig := m) (exp := 0)
      (by simpa [code] using bound) div (by simp [frac])
    rw [show ((max 1 0 : Nat) : Int) - 1075 = ((0 : Nat) : Int) - 1074 by decide, mul_assoc, scale_value] at h
    simpa only [code, Nat.zero_mul, Nat.zero_add] using h
  by_cases carry : m = 2 * fraction
  · subst m
    have div : code / fraction = e + 2 := by dsimp [code, fraction]; lia
    have frac : code % fraction = 0 := by dsimp [code, fraction]; lia
    have h := pack_value negative (sig := fraction) bound div (by simp [frac])
    have exp_cast : ((max 1 (e + 2) : Nat) : Int) - 1075 = ((e + 1 : Nat) : Int) - 1074 := by
      rw [max_eq_right (by lia : 1 ≤ e + 2)]
      push_cast
      ring
    rw [exp_cast, mul_assoc, scale_value, pow_succ] at h
    convert h using 1
    push_cast
    ring
  · have div : code / fraction = e + 1 := by dsimp [code, fraction] at *; lia
    have frac : code % fraction = m - fraction := by dsimp [code, fraction] at *; lia
    have h := pack_value negative (sig := m) bound div (by simp [frac]; lia)
    have exp_cast : ((max 1 (e + 1) : Nat) : Int) - 1075 = (e : Int) - 1074 := by
      rw [max_eq_right (by lia : 1 ≤ e + 1)]
      push_cast
      ring
    simpa only [exp_cast, mul_assoc, scale_value] using h

end Vjl.Binary64.Round
