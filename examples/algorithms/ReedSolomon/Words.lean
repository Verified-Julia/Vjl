/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.ForneyMath
import ReedSolomon.Field
import ReedSolomon.PolynomialModel
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Nat.Digits.Lemmas

open Vjl

namespace ReedSolomon

def rsPoint {n : Nat} (i : Fin n) : GF256 := alpha ^ i.val

def errorSupport (received original : List Int) : Finset (Fin received.length) :=
  Finset.univ.filter fun i => received.getD i.val 0 ≠ original.getD i.val 0

def errorAmplitude (received original : List Int) (i : Fin received.length) : GF256 :=
  ofInt (received.getD i.val 0) - ofInt (original.getD i.val 0)


def LocatesErrors (received syndromes locator : List Int) : Prop :=
  ∀ x, ByteWord x → x.length = received.length →
    2 * (errorSupport received x).card ≤ syndromes.length →
    bytePolynomial syndromes = errorSyndrome (errorSupport received x) rsPoint
      (errorAmplitude received x) syndromes.length →
    bytePolynomial locator = errorLocator (errorSupport received x) rsPoint

def RepairsErrors (received syndromes locator out : List Int) : Prop :=
  ∀ x, ByteWord x → x.length = received.length →
    2 * (errorSupport received x).card ≤ syndromes.length →
    bytePolynomial syndromes = errorSyndrome (errorSupport received x) rsPoint
      (errorAmplitude received x) syndromes.length →
    bytePolynomial locator = errorLocator (errorSupport received x) rsPoint → out = x

theorem eq_of_error_values {received x out : List Int} (bytes : ByteWord x)
    (len : x.length = received.length) (size : out.length = received.length)
    (corrected : ∀ i ∈ errorSupport received x, out.getD i.val 0 =
      toInt (ofInt (received.getD i.val 0) - errorAmplitude received x i))
    (untouched : ∀ i : Fin received.length, i ∉ errorSupport received x →
      out.getD i.val 0 = received.getD i.val 0) : out = x := by
  apply List.ext_getElem (size.trans len.symm)
  intro j ho hx
  let i : Fin received.length := ⟨j, size ▸ ho⟩
  have eq : out.getD i.val 0 = x.getD i.val 0 := by
    by_cases bad : i ∈ errorSupport received x
    · rw [corrected i bad, errorAmplitude, sub_sub_cancel, toInt_ofInt (byteWord_getD bytes _)]
    · exact (untouched i bad).trans (by simpa [errorSupport] using bad)
  simpa only [i, List.getD_eq_getElem _ _ ho, List.getD_eq_getElem _ _ hx] using eq

theorem rsPoint_injective {n : Nat} (hn : n ≤ 255) : Function.Injective (@rsPoint n) := by
  intro i j h
  exact Fin.ext (alpha_pow_injective (i.isLt.trans_le hn) (j.isLt.trans_le hn) h)

theorem rsPoint_ne_zero {n : Nat} (i : Fin n) : rsPoint i ≠ 0 :=
  pow_ne_zero i.val alpha_ne_zero

theorem errorAmplitude_ne_zero {received original : List Int} (ry : ByteWord received)
    (rx : ByteWord original) {i : Fin received.length} (hi : i ∈ errorSupport received original) :
    errorAmplitude received original i ≠ 0 := by
  rw [errorAmplitude, sub_ne_zero, ne_eq, ofInt_inj (byteWord_getD ry _) (byteWord_getD rx _)]
  exact (Finset.mem_filter.mp hi).2

private def wordDigit (number : Int) (i : Nat) : Int := number / 256 ^ i % 256

private theorem wordDigit_fits (z : Int) (i : Nat) : IntTy.u8.InRange (wordDigit z i) := by
  have h := Int.emod_lt_of_pos (z / 256 ^ i) (by decide : (0 : Int) < 256)
  exact ⟨Int.emod_nonneg _ (by decide), by change z / 256 ^ i % 256 ≤ 255; lia⟩

private theorem word_as_digits (u : Int) (n : Nat) :
    Specs.rs_word u n = List.ofFn (fun j : Fin n => wordDigit u j.val) := by
  apply List.ext_getElem
  · simp [Specs.rs_word]
  · intro j _ _
    have shift : (1 + (j : Int)).toNat - 1 = j := by lia
    simp [Specs.rs_word, irange, wordDigit, shift, Int.fdiv_eq_ediv_of_nonneg,
      Int.fmod_eq_emod_of_nonneg, pow_nonneg]

theorem candidate_length (u : Int) (n : Nat) : (Specs.rs_word u n).length = n := by
  simp [word_as_digits]

theorem candidate_bytes (u : Int) (n : Nat) : ByteWord (Specs.rs_word u n) := by
  rw [word_as_digits]
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact wordDigit_fits u i.val

def packWord (xs : List Int) : Int := (Nat.ofDigits 256 (xs.map Int.toNat) : ℕ)

theorem candidate_covers {x : List Int} (hx : ByteWord x) :
    packWord x ∈ irange 0 (256 ^ x.length - 1) ∧ Specs.rs_word (packWord x) x.length = x := by
  let digits := x.map Int.toNat
  have bounded : ∀ a ∈ digits, a < 256 := by
    intro a ha
    obtain ⟨b, hb, rfl⟩ := List.mem_map.mp ha
    have le : b ≤ 255 := (hx b hb).2
    lia
  have cap := Nat.ofDigits_lt_base_pow_length (by decide : 1 < 256) bounded
  rw [show digits.length = x.length by simp [digits]] at cap
  refine ⟨mem_irange.mpr ⟨Int.natCast_nonneg _, ?_⟩, ?_⟩
  · have fit : (packWord x : Int) < 256 ^ x.length := by unfold packWord; exact_mod_cast cap
    lia
  rw [word_as_digits]
  apply List.ext_getElem (by simp)
  intro j _ hj
  rw [List.getElem_ofFn]
  have first : (digits.drop j).head! = x[j].toNat := by
    simp [digits, List.head!_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hj]
  have digit : Nat.ofDigits 256 digits / 256 ^ j % 256 = x[j].toNat := by
    rw [Nat.ofDigits_div_pow_eq_ofDigits_drop j (by decide) digits bounded,
      Nat.ofDigits_mod_eq_head!, first, Nat.mod_eq_of_lt (bounded _ (List.mem_map.mpr ⟨x[j],List.getElem_mem hj,rfl⟩))]
  have pos := (hx x[j] (List.getElem_mem hj)).1
  simpa only [wordDigit, packWord, digits, Int.natCast_emod, Int.natCast_ediv, Nat.cast_pow, Nat.cast_ofNat,
    Int.toNat_of_nonneg pos] using congrArg (fun n : ℕ => (n : Int)) digit

theorem distance_defined {x received : List Int} (len : x.length = received.length) :
    Specs.rs_distance.ok x received := by
  intro i hi
  simpa only [len] using mem_irange.mp hi

theorem distance_eq_card {x received : List Int} (len : x.length = received.length) :
    Specs.rs_distance x received = (errorSupport received x).card := by
  unfold Specs.rs_distance
  let mismatch (i : Fin received.length) : Int := if received.getD i.val 0 ≠ x.getD i.val 0 then 1 else 0
  have asList : ((irange 1 x.length).map (fun i =>
      if (1 ≤ i ∧ i ≤ (received.length : Int)) ∧ x⟦i⟧ ≠ received⟦i⟧ then (1 : Int) else 0)) =
      List.ofFn mismatch := by
    apply List.ext_getElem
    · simp [len]
    · intro j _ hj
      have bound : j < received.length := by simpa using hj
      simp only [List.getElem_map, List.getElem_ofFn, irange]
      have hindex : 1 + (j : Int) ≤ received.length := by lia
      simp [idx, mismatch, List.getElem_range, hindex, eq_comm, bound]
      split_ifs <;> grind
  rw [asList, List.sum_ofFn]
  exact Finset.sum_boole _ _

end ReedSolomon
