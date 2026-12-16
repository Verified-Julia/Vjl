/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import NumberTheory.DivisionPolynomials
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Degree
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.FieldTheory.Separable

namespace Vjl.DivisionPolynomials

open WeierstrassCurve Affine Polynomial

section Fibres

variable {K : Type*} [Field K] {F G : K[X]} {m : ℕ}

theorem wronskian_coeff (degree_F : F.natDegree ≤ m + 1) (degree_G : G.natDegree ≤ m) :
    (derivative F * G - F * derivative G).coeff (m + m) = F.coeff (m + 1) * G.coeff m := by
  have first : (derivative F * G).coeff (m + m) = F.coeff (m + 1) * (m + 1) * G.coeff m := by
    rw [coeff_mul_add_eq_of_natDegree_le ((natDegree_derivative_le F).trans (by lia)) degree_G, coeff_derivative]
  have second : (F * derivative G).coeff (m + m) = F.coeff (m + 1) * (G.coeff m * m) := by
    cases m with
    | zero =>
      rw [derivative_of_natDegree_zero (Nat.le_zero.mp degree_G)]
      simp
    | succ j =>
      rw [show j + 1 + (j + 1) = j + 1 + 1 + j by ring,
        coeff_mul_add_eq_of_natDegree_le degree_F ((natDegree_derivative_le G).trans (by lia)), coeff_derivative]
      push_cast
      ring
  rw [coeff_sub, first, second]
  ring

theorem nodup_roots_fibre [DecidableEq K] (degree_F : F.natDegree ≤ m + 1) (degree_G : G.natDegree ≤ m)
    (leading : F.coeff (m + 1) * G.coeff m ≠ 0) (disjoint : ∀ x, F.eval x = 0 → G.eval x = 0 → False)
    {c : K}
    (generic : c ∉ (derivative F * G - F * derivative G).roots.toFinset.image
      fun x => F.eval x / G.eval x) :
    (F - C c * G).roots.Nodup := by
  have wronskian : derivative F * G - F * derivative G ≠ 0 := fun zero =>
    leading (by rw [← wronskian_coeff degree_F degree_G, zero, coeff_zero])
  have nonzero : F - C c * G ≠ 0 := by
    intro zero
    have top := congrArg (fun p => p.coeff (m + 1)) zero
    simp only [coeff_sub, coeff_C_mul, coeff_eq_zero_of_natDegree_lt (show G.natDegree < m + 1 by lia),
      mul_zero, sub_zero, coeff_zero] at top
    exact leading (by rw [top, zero_mul])
  rw [Multiset.nodup_iff_count_le_one]
  intro x
  rw [count_roots]
  by_contra repeated
  obtain ⟨root, root'⟩ := (one_lt_rootMultiplicity_iff_isRoot (t := x) nonzero).mp (by lia)
  simp only [IsRoot.def, derivative_sub, derivative_C_mul, eval_sub, eval_mul, eval_C] at root root'
  have regular : G.eval x ≠ 0 := fun zero =>
    disjoint x (by rw [zero, mul_zero, sub_zero] at root; exact root) zero
  refine generic (Finset.mem_image.mpr ⟨x, ?_, ?_⟩)
  · rw [Multiset.mem_toFinset, mem_roots wronskian]
    simp only [IsRoot.def, eval_sub, eval_mul]
    linear_combination G.eval x * root' - (derivative G).eval x * root
  · rw [div_eq_iff regular]
    linear_combination root

end Fibres

section Closed

variable {L : Type*} [Field L] {W : Affine L}

theorem exists_ordinate [IsAlgClosed L] (x : L) : ∃ y, W.Equation x y := by
  obtain ⟨y, root⟩ := IsAlgClosed.exists_root
    (C 1 * X ^ 2 + C (W.a₁ * x + W.a₃) * X + C (-(x ^ 3 + W.a₂ * x ^ 2 + W.a₄ * x + W.a₆)))
    (by rw [degree_quadratic one_ne_zero]; decide)
  refine ⟨y, (W.equation_iff x y).mpr ?_⟩
  simp only [IsRoot.def, eval_add, eval_mul, eval_C, eval_pow, eval_X] at root
  linear_combination root

def abscissa : W.Point → L
  | .zero => 0
  | .some x _ _ => x

theorem abscissa_neg (P : W.Point) : abscissa (-P) = abscissa P := by
  cases P <;> rfl

theorem opposite_of_abscissa [DecidableEq L] {P Q : W.Point} (nonzero : P ≠ 0) (nonzero' : Q ≠ 0)
    (same : abscissa P = abscissa Q) : P = Q ∨ P = -Q := by
  cases P with
  | zero => exact (nonzero rfl).elim
  | some x y nonsingular =>
    cases Q with
    | zero => exact (nonzero' rfl).elim
    | some x' y' nonsingular' =>
      simp only [abscissa] at same
      subst same
      exact Point.xRep_eq_xRep_iff.mp rfl

theorem nodup_roots_preΨ [IsAlgClosed L] [W.IsElliptic] {n : ℕ} (odd : Odd n) (unit : (n : L) ≠ 0) :
    (W.preΨ n).roots.Nodup := by
  classical
  have odd' : Odd (n : ℤ) := by exact_mod_cast odd
  have positive : 1 ≤ n ^ 2 := Nat.one_le_pow _ _ odd.pos
  obtain ⟨m, square⟩ : ∃ m, n ^ 2 = m + 1 := ⟨n ^ 2 - 1, by lia⟩
  have degree_F : (W.Φ n).natDegree ≤ m + 1 := by
    have bound := W.natDegree_Φ_le n
    rwa [Int.natAbs_natCast, square] at bound
  have degree_G : (W.ΨSq n).natDegree ≤ m := by
    have bound := W.natDegree_ΨSq_le n
    rw [Int.natAbs_natCast] at bound
    lia
  have leading_F : (W.Φ n).coeff (m + 1) = 1 := by
    have leading := W.coeff_Φ n
    rwa [Int.natAbs_natCast, square] at leading
  have leading_G : (W.ΨSq n).coeff m = (n : L) ^ 2 := by
    have leading := W.coeff_ΨSq n
    rw [Int.natAbs_natCast, show n ^ 2 - 1 = m by lia] at leading
    exact_mod_cast leading
  have point : ∀ x, ∃ y, W.Nonsingular x y := fun x =>
    (exists_ordinate x).imp fun _ equation => equation_iff_nonsingular.mp equation
  have disjoint : ∀ x, (W.Φ n).eval x = 0 → (W.ΨSq n).eval x = 0 → False := fun x first second => by
    obtain ⟨y, nonsingular⟩ := point x
    exact not_both nonsingular odd first second
  obtain ⟨c, generic⟩ := Infinite.exists_notMem_finset
    ((derivative (W.Φ n) * W.ΨSq n - W.Φ n * derivative (W.ΨSq n)).roots.toFinset.image
      fun x => (W.Φ n).eval x / (W.ΨSq n).eval x)
  have nodup := nodup_roots_fibre degree_F degree_G
    (by rw [leading_F, leading_G, one_mul]; exact pow_ne_zero 2 unit) disjoint generic
  have degree_H : (W.Φ n - C c * W.ΨSq n).natDegree = m + 1 := by
    have degree : (W.Φ n).natDegree = m + 1 := by rw [W.natDegree_Φ, Int.natAbs_natCast, square]
    rw [natDegree_sub_eq_left_of_natDegree_lt, degree]
    rw [degree]
    exact (natDegree_C_mul_le _ _).trans_lt (by lia)
  have card_T : (W.Φ n - C c * W.ΨSq n).roots.toFinset.card = m + 1 := by
    rw [Multiset.toFinset_card_of_nodup nodup, IsAlgClosed.card_roots_eq_natDegree, degree_H]
  have fibre : ∀ x ∈ (W.Φ n - C c * W.ΨSq n).roots.toFinset, ∃ P : W.Point, abscissa P = x ∧
      ∃ (y' : L) (nonsingular' : W.Nonsingular c y'), n • P = Point.some c y' nonsingular' := by
    intro x member
    have root := (mem_roots'.mp (Multiset.mem_toFinset.mp member)).2
    simp only [IsRoot.def, eval_sub, eval_mul, eval_C] at root
    obtain ⟨y, nonsingular⟩ := point x
    have regular : (W.ΨSq n).eval x ≠ 0 := fun zero =>
      disjoint x (by rw [zero, mul_zero, sub_zero] at root; exact root) zero
    obtain ⟨y', nonsingular', multiple⟩ := multiple_abscissa nonsingular odd regular
    have value : (W.Φ n).eval x / (W.ΨSq n).eval x = c := by
      rw [div_eq_iff regular]
      linear_combination root
    revert nonsingular'
    rw [value]
    intro nonsingular' multiple
    exact ⟨Point.some x y nonsingular, rfl, y', nonsingular', multiple⟩
  obtain ⟨x₀, member₀⟩ := Finset.card_pos.mp (by lia : 0 < (W.Φ n - C c * W.ΨSq n).roots.toFinset.card)
  obtain ⟨-, -, y₀, nonsingular₀, -⟩ := fibre x₀ member₀
  have aligned : ∀ x ∈ (W.Φ n - C c * W.ΨSq n).roots.toFinset, ∃ P : W.Point, abscissa P = x ∧
      n • P = Point.some c y₀ nonsingular₀ := by
    intro x member
    obtain ⟨P, coordinate, y', nonsingular', multiple⟩ := fibre x member
    rcases Y_eq_of_X_eq nonsingular'.1 nonsingular₀.1 rfl with same | opposite
    · subst same
      exact ⟨P, coordinate, multiple⟩
    · subst opposite
      refine ⟨-P, by rw [abscissa_neg, coordinate], ?_⟩
      rw [smul_neg, multiple, Point.neg_some]
      simp only [negY, Point.some.injEq, true_and]
      ring
  choose! g coordinate multiple using aligned
  have injective : Set.InjOn g (W.Φ n - C c * W.ΨSq n).roots.toFinset := fun a member b member' same => by
    rw [← coordinate a member, ← coordinate b member', same]
  set N := ((W.Φ n - C c * W.ΨSq n).roots.toFinset.erase x₀).image fun x => g x - g x₀ with N_def
  have card_N : N.card = m := by
    rw [N_def, Finset.card_image_of_injOn, Finset.card_erase_of_mem member₀, card_T]
    · rfl
    · intro a member b member' same
      exact injective (Finset.mem_of_mem_erase member) (Finset.mem_of_mem_erase member')
        (sub_left_injective same)
  have torsion : ∀ P ∈ N, P ≠ 0 ∧ n • P = 0 := by
    intro P member
    obtain ⟨x, member', rfl⟩ := Finset.mem_image.mp member
    obtain ⟨different, member''⟩ := Finset.mem_erase.mp member'
    exact ⟨fun zero => different (injective member'' member₀ (sub_eq_zero.mp zero)),
      by rw [smul_sub, multiple x member'', multiple x₀ member₀, sub_self]⟩
  have nonzero : W.preΨ n ≠ 0 := W.preΨ_ne_zero (by exact_mod_cast unit)
  have image : N.image abscissa ⊆ (W.preΨ n).roots.toFinset := by
    intro b member
    obtain ⟨P, member', rfl⟩ := Finset.mem_image.mp member
    obtain ⟨nonzero', zero⟩ := torsion P member'
    cases P with
    | zero => exact (nonzero' rfl).elim
    | some x y nonsingular =>
      rw [Multiset.mem_toFinset, mem_roots nonzero]
      exact root_of_torsion nonsingular odd zero
  have fibres : ∀ b ∈ N.image abscissa, (N.filter fun P => abscissa P = b).card ≤ 2 := by
    intro b member
    obtain ⟨P₀, member₀, rfl⟩ := Finset.mem_image.mp member
    refine (Finset.card_le_card (t := {P₀, -P₀}) ?_).trans Finset.card_le_two
    intro P member'
    obtain ⟨member'', same⟩ := Finset.mem_filter.mp member'
    rw [Finset.mem_insert, Finset.mem_singleton]
    exact opposite_of_abscissa (torsion P member'').1 (torsion P₀ member₀).1 same
  have count := Finset.card_le_mul_card_image N 2 fibres
  have bound := Finset.card_le_card image
  have distinct := Multiset.toFinset_card_le (W.preΨ n).roots
  have total := Polynomial.card_roots' (W.preΨ n)
  have degree := W.natDegree_preΨ_le n
  simp only [Int.natAbs_natCast, Int.not_even_iff_odd.mpr odd', ↓reduceIte] at degree
  exact Multiset.toFinset_card_eq_card_iff_nodup.mp (by lia)

end Closed

theorem separable_preΨ {F : Type*} [Field F] (W : Affine F) [W.IsElliptic] {n : ℕ} (odd : Odd n)
    (unit : (n : F) ≠ 0) : (W.preΨ n).Separable := by
  have unit' : (n : AlgebraicClosure F) ≠ 0 := by
    rw [← map_natCast (algebraMap F (AlgebraicClosure F))]
    exact (_root_.map_ne_zero _).mpr unit
  rw [← separable_map (algebraMap F (AlgebraicClosure F)), ← map_preΨ]
  exact (nodup_roots_iff_of_splits (preΨ_ne_zero _ (by exact_mod_cast unit')) (IsAlgClosed.splits _)).mp
    (nodup_roots_preΨ (W := W.map (algebraMap F (AlgebraicClosure F))) odd unit')

theorem squarefree_preΨ {F : Type*} [Field F] (W : Affine F) [W.IsElliptic] {n : ℕ} (odd : Odd n)
    (unit : (n : F) ≠ 0) : Squarefree (W.preΨ n) :=
  (separable_preΨ W odd unit).squarefree

theorem dvd_of_vanishing {F L : Type*} [Field F] [Field L] [IsAlgClosed L] [Algebra F L] {h g : F[X]}
    (separable : h.Separable) (vanishing : ∀ r : L, aeval r h = 0 → aeval r g = 0) : h ∣ g := by
  by_cases zero : g = 0
  · exact zero ▸ dvd_zero h
  rw [← map_dvd_map' (algebraMap F L)]
  have nonzero : g.map (algebraMap F L) ≠ 0 := Polynomial.map_ne_zero zero
  refine Splits.dvd_of_roots_le_roots (IsAlgClosed.splits _) (Polynomial.map_ne_zero separable.ne_zero) ?_
  refine (Multiset.le_iff_subset (nodup_roots separable.map)).mpr fun r member => ?_
  rw [mem_roots nonzero, IsRoot.def, eval_map_algebraMap]
  refine vanishing r ?_
  rw [← eval_map_algebraMap]
  exact (mem_roots'.mp member).2

end Vjl.DivisionPolynomials
