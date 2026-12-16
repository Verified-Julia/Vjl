/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Lemmas
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Algebra.Polynomial.Splits
import Mathlib.Data.List.ToFinsupp
import Mathlib.Data.Int.Interval

namespace Vjl.PrimeFieldPolynomials

open Polynomial

noncomputable def toPoly (p : Nat) (c : List Int) : (ZMod p)[X] :=
  ⟨(c.map (Int.cast : Int → ZMod p)).toFinsupp⟩

theorem idx_beyond {c : List Int} {k : Int} (beyond : (c.length : Int) < k) : c⟦k⟧ = 0 := by
  unfold idx
  rw [List.getD_eq_default _ _ (by lia)]
  rfl

theorem choose_then {α : Type} {condition : Prop} [Decidable condition] (holds : condition) (a b : α) :
    (if condition then a else b) = a := by
  simp [holds]

theorem idx_guard (c : List Int) (k : Int) : (if k ≤ (c.length : Int) then c⟦k⟧ else 0) = c⟦k⟧ := by
  split
  · rfl
  · rw [idx_beyond (by lia)]

theorem coeff_toPoly (p : Nat) (c : List Int) (i : Nat) :
    (toPoly p c).coeff i = ((c⟦(i : Int) + 1⟧ : Int) : ZMod p) := by
  change ((c.map (Int.cast : Int → ZMod p)).toFinsupp : Nat → ZMod p) i = _
  rw [List.toFinsupp_apply]
  by_cases inside : i < c.length
  · rw [idx_succ_getElem c inside, List.getD_eq_getElem _ _ (by simpa using inside)]
    simp
  · rw [idx_beyond (by lia), List.getD_eq_default _ _ (by simpa using inside)]
    simp

theorem cast_fmod (p : Nat) [NeZero p] (a : Int) : ((a.fmod p : Int) : ZMod p) = a := by
  rw [Int.fmod_eq_emod_of_nonneg _ (by positivity), ZMod.intCast_mod]

theorem coeff_tabulate (p : Nat) (f : Int → Int) (n : Int) (i : Nat) :
    (toPoly p ((irange 1 n).map f)).coeff i = if (i : Int) < n then ((f (i + 1) : Int) : ZMod p) else 0 := by
  rw [coeff_toPoly]
  split
  · rw [idx_map_irange f (by lia) (by lia)]
  · rw [idx_beyond (by simp only [List.length_map, length_irange]; lia)]
    simp

theorem toPoly_nil (p : Nat) : toPoly p [] = 0 := by
  ext i
  simp [coeff_toPoly, idx_beyond]

theorem toPoly_singleton (p : Nat) (a : Int) : toPoly p [a] = C (a : ZMod p) := by
  ext i
  rw [coeff_toPoly, coeff_C]
  cases i with
  | zero => simp [idx]
  | succ i => rw [idx_beyond (by simp)]; simp

theorem toPoly_X (p : Nat) : toPoly p [0, 1] = X := by
  ext i
  rw [coeff_toPoly, coeff_X]
  match i with
  | 0 => simp [idx]
  | 1 => simp [idx]
  | i + 2 => rw [idx_beyond (by simp; lia)]; simp

theorem degree_toPoly_lt (p : Nat) (c : List Int) : (toPoly p c).degree < c.length := by
  rw [degree_lt_iff_coeff_zero]
  intro i beyond
  rw [coeff_toPoly, idx_beyond (by lia)]
  simp

theorem natDegree_toPoly (p : Nat) {c : List Int} (nonempty : c ≠ [])
    (leading : ((c⟦(c.length : Int)⟧ : Int) : ZMod p) ≠ 0) :
    (toPoly p c).natDegree + 1 = c.length := by
  have positive : 0 < c.length := List.length_pos_iff.mpr nonempty
  have top : (toPoly p c).coeff (c.length - 1) ≠ 0 := by
    rw [coeff_toPoly]
    convert leading using 3
    lia
  have nonzero : toPoly p c ≠ 0 := fun zero => top (by simp [zero])
  have below := (natDegree_lt_iff_degree_lt nonzero).mpr (degree_toPoly_lt p c)
  have above := le_natDegree_of_ne_zero top
  lia

theorem toPoly_ne_zero (p : Nat) {c : List Int} (nonempty : c ≠ [])
    (leading : ((c⟦(c.length : Int)⟧ : Int) : ZMod p) ≠ 0) : toPoly p c ≠ 0 := by
  intro zero
  have degree := natDegree_toPoly p nonempty leading
  have top : (toPoly p c).coeff (c.length - 1) ≠ 0 := by
    rw [coeff_toPoly]
    convert leading using 3
    have positive : 0 < c.length := List.length_pos_iff.mpr nonempty
    lia
  exact top (by simp [zero])

theorem slice_prefix {α : Type} (c : List α) (n : Int) : slice c 1 n = c.take n.toNat := by
  simp [slice]

theorem idx_take {c : List Int} {n : Nat} {k : Int} (positive : 1 ≤ k) (inside : k ≤ n) :
    (c.take n)⟦k⟧ = c⟦k⟧ := by
  unfold idx
  have inside' : (k - 1).toNat < n := by lia
  simp only [List.getD_eq_getElem?_getD, List.getElem?_take, inside', ↓reduceIte]

structure Canonical (p : Nat) (c : List Int) : Prop where
  reduced : ∀ x ∈ c, 0 ≤ x ∧ x < p
  trimmed : c = [] ∨ c⟦(c.length : Int)⟧ ≠ 0

theorem Canonical.nil (p : Nat) : Canonical p [] := ⟨by simp, Or.inl rfl⟩

theorem Canonical.leading {p : Nat} {c : List Int} (canonical : Canonical p c) (nonempty : c ≠ []) :
    ((c⟦(c.length : Int)⟧ : Int) : ZMod p) ≠ 0 := by
  have positive : 0 < c.length := List.length_pos_iff.mpr nonempty
  have bounds := canonical.reduced _ (idx_mem (xs := c) (i := c.length) (by lia) (by lia))
  have nonzero := canonical.trimmed.resolve_left nonempty
  rw [Ne, ZMod.intCast_zmod_eq_zero_iff_dvd]
  intro divides
  have := Int.le_of_dvd (by lia) divides
  lia

theorem Canonical.natDegree {p : Nat} {c : List Int} (canonical : Canonical p c) (nonempty : c ≠ []) :
    (toPoly p c).natDegree + 1 = c.length :=
  natDegree_toPoly p nonempty (canonical.leading nonempty)

theorem Canonical.ne_zero {p : Nat} {c : List Int} (canonical : Canonical p c) (nonempty : c ≠ []) :
    toPoly p c ≠ 0 :=
  toPoly_ne_zero p nonempty (canonical.leading nonempty)

theorem reduced_tabulate (p : Nat) [NeZero p] (f : Int → Int) (n : Int) :
    ∀ x ∈ (irange 1 n).map (fun k => (f k).fmod p), 0 ≤ x ∧ x < p := by
  intro x member
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp member
  have positive : (0 : Int) < p := by have := NeZero.pos p; lia
  rw [Int.fmod_eq_emod_of_nonneg _ positive.le]
  exact ⟨Int.emod_nonneg _ positive.ne', Int.emod_lt_of_pos _ positive⟩

theorem sum_irange{A : Type*} [AddCommMonoid A] (f : Int → A) (a b : Int) :
    ((irange a b).map f).sum = ∑ j ∈ Finset.Icc a b, f j := by
  have distinct : (irange a b).Nodup := by
    unfold irange
    exact List.Nodup.map (fun x y h => by simpa using h) List.nodup_range
  have members : (irange a b).toFinset = Finset.Icc a b := by
    ext j
    simp
  rw [← members, List.sum_toFinset f distinct]

theorem coeff_mul_toPoly (p : Nat) (c d : List Int) (n : Nat) :
    (toPoly p c * toPoly p d).coeff n =
      ((((irange (max 1 ((n : Int) + 1 - d.length + 1)) (min ((n : Int) + 1) c.length)).map
        (fun j => c⟦j⟧ * d⟦(n : Int) + 1 - j + 1⟧)).sum : Int) : ZMod p) := by
  rw [sum_irange, Int.cast_sum, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have shifted : ∑ i ∈ Finset.range (n + 1), (toPoly p c).coeff i * (toPoly p d).coeff (n - i) =
      ∑ j ∈ Finset.Icc (1 : Int) ((n : Int) + 1),
        (((c⟦j⟧ * d⟦(n : Int) + 1 - j + 1⟧ : Int)) : ZMod p) := by
    refine Finset.sum_bij (fun i _ => (i : Int) + 1) ?_ ?_ ?_ ?_
    · intro i member
      have := Finset.mem_range.mp member
      exact Finset.mem_Icc.mpr ⟨by lia, by lia⟩
    · intro i _ j _ same
      lia
    · intro j member
      obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp member
      exact ⟨(j - 1).toNat, Finset.mem_range.mpr (by lia), by lia⟩
    · intro i member
      have := Finset.mem_range.mp member
      rw [coeff_toPoly, coeff_toPoly, Int.cast_mul]
      congr 3
      lia
  rw [shifted]
  symm
  refine Finset.sum_subset ?_ ?_
  · intro j member
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp member
    exact Finset.mem_Icc.mpr ⟨by lia, by lia⟩
  · intro j member outside
    obtain ⟨lower, upper⟩ := Finset.mem_Icc.mp member
    have escaped : ¬(max 1 ((n : Int) + 1 - d.length + 1) ≤ j ∧ j ≤ min ((n : Int) + 1) c.length) :=
      fun inside => outside (Finset.mem_Icc.mpr inside)
    by_cases high : (c.length : Int) < j
    · rw [idx_beyond high]
      simp
    · rw [idx_beyond (k := (n : Int) + 1 - j + 1) (by lia)]
      simp

theorem cast_inverse (p : Nat) [Fact p.Prime] (a : Int) (unit : (a : ZMod p) ≠ 0) :
    (((a ^ ((p : Int) - 2).toNat).fmod p : Int) : ZMod p) = (a : ZMod p)⁻¹ := by
  have large := (Fact.out : p.Prime).two_le
  rw [cast_fmod, Int.cast_pow, show ((p : Int) - 2).toNat = p - 2 by lia]
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← pow_succ, show p - 2 + 1 = p - 1 by lia]
  exact ZMod.pow_card_sub_one_eq_one unit

structure IsGcd {R : Type*} [CommRing R] (D a b : R[X]) : Prop where
  left : D ∣ a
  right : D ∣ b
  greatest : ∀ e, e ∣ a → e ∣ b → e ∣ D

theorem IsGcd.of_mod {K : Type*} [Field K] {D c g : K[X]} (step : IsGcd D g (c % g)) : IsGcd D c g := by
  have split := EuclideanDomain.div_add_mod c g
  refine ⟨?_, step.left, fun e left right => step.greatest e right ?_⟩
  · rw [← split]
    exact dvd_add (step.left.mul_right _) step.right
  · have : c % g = c - g * (c / g) := by rw [eq_sub_iff_add_eq']; exact split
    rw [this]
    exact dvd_sub left (right.mul_right _)

theorem IsGcd.of_zero {K : Type*} [Field K] {c : K[X]} {u : K} (unit : u ≠ 0) : IsGcd (C u * c) c 0 := by
  refine ⟨?_, dvd_zero _, fun e left _ => left.mul_left _⟩
  exact ⟨C u⁻¹, by rw [mul_comm (C u), mul_assoc, ← C_mul, mul_inv_cancel₀ unit, C_1, mul_one]⟩

theorem IsGcd.of_dvd_sub {R : Type*} [CommRing R] {D a b b' : R[X]} (gcd : IsGcd D a b) (same : a ∣ b - b') :
    IsGcd D a b' := by
  refine ⟨gcd.left, ?_, fun e left right => gcd.greatest e left ?_⟩
  · have := dvd_sub gcd.right (gcd.left.trans same)
    simpa using this
  · have := dvd_add right (left.trans same)
    simpa using this

theorem natDegree_gcd_frobenius (p : Nat) [Fact p.Prime] {f D : (ZMod p)[X]} (nonzero : f ≠ 0)
    (gcd : IsGcd D f (X ^ p - X)) :
    D.natDegree = (Finset.univ.filter fun c : ZMod p => f.eval c = 0).card := by
  classical
  have prime := (Fact.out : p.Prime)
  have frobenius_ne : (X ^ p - X : (ZMod p)[X]) ≠ 0 := X_pow_sub_X_ne_zero prime.one_lt
  have frobenius_roots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    have := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rwa [ZMod.card] at this
  have frobenius_splits : Splits (X ^ p - X : (ZMod p)[X]) := by
    rw [splits_iff_card_roots, frobenius_roots, natDegree_X_pow_sub_X prime.one_lt]
    simp [ZMod.card]
  have splits := frobenius_splits.of_dvd frobenius_ne gcd.right
  have distinct : D.roots.Nodup := by
    refine Multiset.nodup_of_le (roots.le_of_dvd frobenius_ne gcd.right) ?_
    rw [frobenius_roots]
    exact Finset.univ.nodup
  have D_ne : D ≠ 0 := fun zero => nonzero (by simpa [zero] using gcd.left)
  rw [splits.natDegree_eq_card_roots, ← Multiset.toFinset_card_of_nodup distinct]
  congr 1
  ext c
  simp only [Multiset.mem_toFinset, mem_roots D_ne, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro root
    have := (dvd_iff_isRoot.mpr root).trans gcd.left
    exact dvd_iff_isRoot.mp this
  · intro root
    refine dvd_iff_isRoot.mp (gcd.greatest _ (dvd_iff_isRoot.mpr root) (dvd_iff_isRoot.mpr ?_))
    simp [IsRoot, ZMod.pow_card]

end Vjl.PrimeFieldPolynomials
