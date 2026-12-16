/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Program

open Polynomial Vjl Vjl.Logic

noncomputable section

namespace ReedSolomon

private theorem take_coeff {p : List Int} {n i : ℕ} (h : i < n) :
    (p.take n).getD i 0 = p.getD i 0 := by
  simp [List.getD_eq_getElem?_getD, h]

private theorem take_trailing {p : List Int} {n : ℕ}
    (h : ∀ j, n ≤ j → ofInt (p.getD j 0) = 0) :
    bytePolynomial (p.take n) = bytePolynomial p := by
  apply bytePolynomial_eq_of_coeff
  intro j
  by_cases hj : j < n
  · rw [take_coeff hj]
  · rw [h _ (by lia), List.getD_eq_default _ _ (by simp; lia), ofInt_zero]

theorem rs_poly_degree.proof : rs_poly_degree.Obligations := by
  vjl_auto2
  all_goals unfold Obl
  case «rs_poly_degree.entry.inv.loop1.trailing» =>
    intro j hj
    rw [List.getD_eq_default _ _ (by simpa using hj), ofInt_zero]
  case «rs_poly_degree.loop1.post.sub(k).normalized» =>
    rw [Int.sub_add_cancel]
    apply canonical_of_last
    have hlen : (p.take k.toNat).length = k.toNat := List.length_take_of_le (by lia)
    rw [hlen, take_coeff (show k.toNat - 1 < k.toNat by lia), ← ofInt_zero]
    have same : k.toNat - 1 = (k - 1).toNat := by lia
    rw [same]
    exact fun eq => ‹p⟦k⟧ ≠ 0› ((ofInt_inj (readByte_fits ‹_› k) (by decide)).mp eq)
  case «rs_poly_degree.loop1.post.sub(k).value» =>
    rw [Int.sub_add_cancel]
    exact take_trailing trailing
  case «rs_poly_degree.loop1.inv.loop1.trailing» =>
    intro j hj
    by_cases h : k.toNat ≤ j
    · exact trailing _ h
    · have eq : j = (k - 1).toNat := by lia
      rw [eq]
      change ofInt p⟦k⟧ = 0
      rw [not_not.mp ‹¬ p⟦k⟧ ≠ 0›, ofInt_zero]
  case «rs_poly_degree.loop1.post(-1).normalized» => simp
  case «rs_poly_degree.loop1.post(-1).value» =>
    apply take_trailing
    intro j _
    exact trailing _ (by lia)

private theorem monomial_entry (n j : ℕ) (a : Int) :
    ((List.replicate (n + 1) 0).set n a).getD j 0 = if j = n then a else 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_set, List.getElem?_replicate]
  split_ifs <;> simp_all

theorem rs_poly_monomial.proof : rs_poly_monomial.Obligations := by
  vjl_auto2
  all_goals unfold Obl
  case «rs_poly_monomial.entry.post().1» => exact canonical_nil
  case «rs_poly_monomial.entry.post().2» => simp [‹a = 0›]
  case «rs_poly_monomial.entry.post(k,a).1» =>
    have hn : (k + 1).toNat = k.toNat + 1 := by lia
    rw [hn, iset_add_one]
    apply canonical_of_last
    simp only [List.length_set, List.length_replicate, Nat.add_sub_cancel, monomial_entry, ite_true]
    exact fun eq => ‹a ≠ 0› ((ofInt_inj ‹_› (by decide)).mp eq)
  case «rs_poly_monomial.entry.post(k,a).2» =>
    have hn : (k + 1).toNat = k.toNat + 1 := by lia
    rw [hn, iset_add_one, C_mul_X_pow_eq_monomial]
    apply Polynomial.ext
    intro j
    rw [bytePolynomial_coeff, monomial_entry, coeff_monomial]
    by_cases hj : j = k.toNat <;> simp [hj]

private theorem productPrefix_begin (p q : List Int) {k : Int} (hk : 0 ≤ k) :
    ofInt 0 = productPrefix p q k.toNat (max 0 (k + 1 - q.length)).toNat := by
  rw [ofInt_zero, productPrefix]
  symm
  apply Finset.sum_eq_zero
  intro j hj
  have hj' := Finset.mem_range.mp hj
  have hq : q.length ≤ k.toNat - j := by
    rw [Int.max_def] at hj'
    split at hj' <;> lia
  rw [bytePolynomial_coeff q, List.getD_eq_default _ _ hq, ofInt_zero, mul_zero]

private theorem productPrefix_end (p q : List Int) {k i : Int} (hk : 0 ≤ k)
    (hi : i ≤ k + 1) (done : min k (p.length - 1 : Int) < i) :
    productPrefix p q k.toNat i.toNat = (bytePolynomial p * bytePolynomial q).coeff k.toNat := by
  rw [productPrefix, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_subset (Finset.range_mono (by lia))
  intro j hj hnot
  have hj' := Finset.mem_range.mp hj
  have hj'' : i.toNat ≤ j := Nat.le_of_not_gt (fun hm => hnot (Finset.mem_range.mpr hm))
  have hp : p.length ≤ j := by
    rw [Int.min_def] at done
    split at done <;> lia
  rw [bytePolynomial_coeff p, List.getD_eq_default _ _ hp, ofInt_zero, zero_mul]

theorem rs_poly_coeff_product.proof : rs_poly_coeff_product.Obligations := by
  vjl_auto2
  all_goals unfold Obl
  case «rs_poly_coeff_product.entry.inv.loop1.partial_sum» => exact productPrefix_begin _ _ ‹_›
  case «rs_poly_coeff_product.loop1.inv.loop1.partial_sum» =>
    have pos : 0 ≤ i := le_trans (le_max_left _ _) index_lo
    have ik : i ≤ k := ‹i ≤ last›.trans (endpoint ▸ min_le_left _ _)
    have step : (i + 1).toNat = i.toNat + 1 := by lia
    have rev : k.toNat - i.toNat = (k - i).toNat := by lia
    rw [fieldXor, ofInt_toInt, ‹res = _›, fieldMul (readByte_fits ‹_› _) (readByte_fits ‹_› _),
      ofInt_toInt, partial_sum, step]
    simp only [productPrefix, Finset.sum_range_succ]
    rw [bytePolynomial_coeff p i.toNat, bytePolynomial_coeff q (k.toNat - i.toNat), rev]
    simp [idx]
  case «rs_poly_coeff_product.loop1.post(a).1» =>
    rw [partial_sum]
    exact productPrefix_end p q k_lo index_hi (by lia)

private theorem read_after (p : List Int) {i : Int} (hi : (p.length : Int) < i) : p⟦i⟧ = 0 :=
  List.getD_eq_default _ _ (by lia)

private theorem axpy_coeff (p q : List Int) (scale shift i : Int) (hs : 0 ≤ shift) (hi : 1 ≤ i) :
    (polyAxpy p q scale shift).coeff (i - 1).toNat =
      ofInt (if i ≤ p.length then p⟦i⟧ else 0) +
      ofInt scale * ofInt (if shift < i ∧ i ≤ shift + q.length then q⟦i - shift⟧ else 0) := by
  rw [polyAxpy, coeff_add, mul_assoc, coeff_C_mul, coeff_X_pow_mul', bytePolynomial_coeff]
  change ofInt p⟦i⟧ + _ = _
  have first : ofInt p⟦i⟧ = ofInt (if i ≤ p.length then p⟦i⟧ else 0) := by
    split
    · rfl
    · rw [read_after p (by lia)]
  rw [first]
  congr 1
  by_cases h : shift < i
  · rw [if_pos (by lia : shift.toNat ≤ (i - 1).toNat), bytePolynomial_coeff]
    have eq : (i - 1).toNat - shift.toNat = (i - shift - 1).toNat := by lia
    rw [eq]
    change _ * ofInt q⟦i - shift⟧ = _
    split
    · rfl
    · rw [read_after q (by lia)]
  · rw [if_neg (show ¬shift.toNat ≤ (i - 1).toNat by lia), if_neg (fun h' => h h'.1), ofInt_zero]

private theorem axpy_done {p q out : List Int} {scale shift i n : Int}
    (hs : 0 ≤ shift) (size : (out.length : Int) = n)
    (extent : n = max (p.length : Int) (shift + q.length)) (done : n < i)
    (written : ∀ j < (i-1).toNat, ofInt (out.getD j 0) = (polyAxpy p q scale shift).coeff j) :
    bytePolynomial out = polyAxpy p q scale shift := by
  apply Polynomial.ext
  intro j
  rw [bytePolynomial_coeff]
  by_cases in_range : j < (i-1).toNat
  · exact written j in_range
  · have full : n ≤ j := by lia
    have slot : ((j : Int) + 1 - 1).toNat = j := by simp
    rw [List.getD_eq_default _ _ (by lia), ← slot, axpy_coeff _ _ _ _ _ hs (by lia)]
    have tooFar : ¬(j : Int) + 1 ≤ p.length := by have := le_max_left (p.length : Int) (shift + q.length); lia
    have tooFarShifted : ¬(shift < (j : Int) + 1 ∧ (j : Int) + 1 ≤ shift + q.length) := by
      have := le_max_right (p.length : Int) (shift + q.length)
      lia
    rw [if_neg tooFar, if_neg tooFarShifted]
    simp

theorem rs_poly_axpy.proof : rs_poly_axpy.Obligations := by
  vjl_auto2
  all_goals unfold Obl
  case «rs_poly_axpy.loop1.post(out,res).normalized» =>
    simpa [slice, max_eq_left (show 0 ≤ res + 1 by lia)] using normalized
  case «rs_poly_axpy.loop1.post(out,res).size» =>
    rw [← extent, ← size]
    exact_mod_cast (show (slice out 1 _).length ≤ out.length by
      rw [length_slice]
      exact (min_le_right _ _).trans (Nat.sub_le _ _))
  case «rs_poly_axpy.loop1.post(out,res).value» =>
    have hv : bytePolynomial (slice out 1 (max (res + 1) 0)) = bytePolynomial out := by
      simpa [slice, max_eq_left (show 0 ≤ res + 1 by lia)] using value
    exact hv.trans (axpy_done shift_lo size extent (by lia) assigned)
  all_goals
    rw [show (i+1-1).toNat = (i-1).toNat+1 by lia]
    apply prefix_write _ 0 _ ofInt _ _ (by lia) _ assigned
    rw [fieldXor, ofInt_toInt, ‹res = _›,
      fieldMul ‹IntTy.u8.InRange scale› (by first | exact readByte_fits ‹_› _ | decide),
      ofInt_toInt, axpy_coeff _ _ _ _ _ shift_lo index_lo]
    split_ifs <;> first | rfl | exfalso; lia

end ReedSolomon
