/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.AlgebraicGeometry.EllipticCurve.DivisionPolynomial.Basic

namespace Vjl.DivisionPolynomials

open WeierstrassCurve Affine

section Sequence

variable {R : Type*} [CommRing R] (b c d : R)

theorem window (m : ℤ) :
    normEDS b c d (m + 2) * normEDS b c d (m - 2) =
      b ^ 2 * (normEDS b c d (m + 1) * normEDS b c d (m - 1)) - c * normEDS b c d m ^ 2 := by
  have relation := IsEllipticNet.normEDS b c d m 2 1 0
  simp only [IsEllipticNet.rel, add_zero, normEDS_one, normEDS_two, show (2 : ℤ) + 1 = 3 by rfl,
    show (2 : ℤ) - 1 = 1 by rfl, normEDS_three] at relation
  linear_combination relation

end Sequence

section Universal

open MvPolynomial

private abbrev U := MvPolynomial (Fin 3) ℤ

private noncomputable def u (n : ℤ) : U := normEDS (X 0) (X 1) (X 1 * X 2 - X 0 ^ 4) n

private theorem u_ne_zero {n : ℤ} (nonzero : n ≠ 0) : u n ≠ 0 := by
  intro vanishes
  have image := congrArg (eval₂Hom (Int.castRingHom ℤ) ![2, 3, 6]) vanishes
  rw [u, map_normEDS] at image
  simp only [map_sub, map_mul, map_pow, eval₂Hom_X', map_zero] at image
  norm_num at image
  exact nonzero image

private theorem u_invariant (n : ℤ) (positive : 1 ≤ n) :
    u (n + 2) * u (n - 1) ^ 2 + u (n - 2) * u (n + 1) ^ 2 =
      u n * (X 2 * (u (n + 1) * u (n - 1)) - X 0 ^ 2 * u n ^ 2) := by
  have scaled : ∀ n : ℤ, 1 ≤ n → X 1 * (u (n + 2) * u (n - 1) ^ 2 + u (n - 2) * u (n + 1) ^ 2) =
      X 1 * (u n * (X 2 * (u (n + 1) * u (n - 1)) - X 0 ^ 2 * u n ^ 2)) := by
    intro n positive
    obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 1 := ⟨(n - 1).toNat, by lia⟩
    clear positive
    induction k with
    | zero => simp [u]
    | succ k hypothesis =>
      rcases Nat.eq_zero_or_pos k with rfl | larger
      · simp [u]
        ring
      · have first := window (X 0 : U) (X 1) (X 1 * X 2 - X 0 ^ 4) (k + 1)
        have second := window (X 0 : U) (X 1) (X 1 * X 2 - X 0 ^ 4) (k + 1 + 1)
        push_cast at hypothesis ⊢
        rw [show (k : ℤ) + 1 + 1 + 2 = k + 4 by ring, show (k : ℤ) + 1 + 1 - 2 = k by ring,
          show (k : ℤ) + 1 + 1 + 1 = k + 3 by ring, show (k : ℤ) + 1 + 1 - 1 = k + 1 by ring] at second ⊢
        rw [show (k : ℤ) + 1 + 2 = k + 3 by ring, show (k : ℤ) + 1 - 2 = k - 1 by ring,
          show (k : ℤ) + 1 + 1 = k + 2 by ring, show (k : ℤ) + 1 - 1 = k by ring] at first hypothesis
        simp only [show (k : ℤ) + 1 + 1 = k + 2 by ring] at second ⊢
        refine mul_left_cancel₀ (u_ne_zero (show (k : ℤ) ≠ 0 by lia)) ?_
        simp only [u] at hypothesis ⊢
        linear_combination X 1 * normEDS (X 0 : U) (X 1) (X 1 * X 2 - X 0 ^ 4) (k + 1) ^ 2 * second +
          normEDS (X 0 : U) (X 1) (X 1 * X 2 - X 0 ^ 4) (k + 3) * hypothesis -
          X 1 * normEDS (X 0 : U) (X 1) (X 1 * X 2 - X 0 ^ 4) (k + 2) ^ 2 * first
  exact mul_left_cancel₀ (X_ne_zero _) (scaled n positive)

theorem invariant {R : Type*} [CommRing R] (b c slope : R) (n : ℤ) (positive : 1 ≤ n) :
    normEDS b c (c * slope - b ^ 4) (n + 2) * normEDS b c (c * slope - b ^ 4) (n - 1) ^ 2 +
        normEDS b c (c * slope - b ^ 4) (n - 2) * normEDS b c (c * slope - b ^ 4) (n + 1) ^ 2 =
      normEDS b c (c * slope - b ^ 4) n *
        (slope * (normEDS b c (c * slope - b ^ 4) (n + 1) * normEDS b c (c * slope - b ^ 4) (n - 1)) -
          b ^ 2 * normEDS b c (c * slope - b ^ 4) n ^ 2) := by
  have image := congrArg (eval₂Hom (Int.castRingHom R) ![b, c, slope]) (u_invariant n positive)
  simp only [u, map_add, map_mul, map_pow, map_sub, map_normEDS, eval₂Hom_X'] at image
  simpa using image

end Universal

section Points

variable {K : Type*} [Field K] [DecidableEq K] (W : Affine K)

noncomputable def slope (x : K) : K := 6 * x ^ 2 + W.b₂ * x + W.b₄

noncomputable def value (x y : K) (n : ℤ) : K :=
  normEDS (2 * y + W.a₁ * x + W.a₃) (W.Ψ₃.eval x)
    (W.Ψ₃.eval x * slope W x - (2 * y + W.a₁ * x + W.a₃) ^ 4) n

omit [DecidableEq K] in
theorem proportional {a₀ a₁ c₀ c₁ b₀ b₁ s r : K} (nonzero : b₀ ≠ 0 ∨ b₁ ≠ 0)
    (product : s * (a₀ * b₀) = r * (c₀ * b₀))
    (sum : s * (a₀ * b₁ + a₁ * b₀) = r * (c₀ * b₁ + c₁ * b₀))
    (last : s * (a₁ * b₁) = r * (c₁ * b₁)) : s * a₀ = r * c₀ ∧ s * a₁ = r * c₁ := by
  rcases nonzero with nonzero | nonzero
  · have first : s * a₀ = r * c₀ := mul_right_cancel₀ nonzero (by linear_combination product)
    exact ⟨first, mul_right_cancel₀ nonzero (by linear_combination sum - b₁ * first)⟩
  · have second : s * a₁ = r * c₁ := mul_right_cancel₀ nonzero (by linear_combination last)
    exact ⟨mul_right_cancel₀ nonzero (by linear_combination sum - b₀ * second), second⟩

variable {W} {x y : K}

omit [DecidableEq K] in
theorem square (equation : W.Equation x y) :
    (2 * y + W.a₁ * x + W.a₃) ^ 2 = 4 * x ^ 3 + W.b₂ * x ^ 2 + 2 * W.b₄ * x + W.b₆ := by
  have curve := (W.equation_iff x y).mp equation
  simp only [b₂, b₄, b₆]
  linear_combination 4 * curve

omit [DecidableEq K] in
theorem cubic : W.Ψ₃.eval x = 3 * x ^ 4 + W.b₂ * x ^ 3 + 3 * W.b₄ * x ^ 2 + 3 * W.b₆ * x + W.b₈ := by
  simp [Ψ₃]

omit [DecidableEq K] in
theorem products (equation : W.Equation x y) (m : ℤ) (positive : 1 ≤ m) :
    let w := value W x y
    let p := x * w m ^ 2 - w (m + 1) * w (m - 1)
    (p * x) ^ 2 - W.b₄ * (p * x) * w m ^ 2 - W.b₆ * (p + w m ^ 2 * x) * w m ^ 2 - W.b₈ * (w m ^ 2) ^ 2 =
        (x * w (m + 1) ^ 2 - w (m + 2) * w m) * (x * w (m - 1) ^ 2 - w m * w (m - 2)) ∧
      2 * (p + w m ^ 2 * x) * (p * x) + W.b₂ * (p * x) * w m ^ 2 + W.b₄ * (p + w m ^ 2 * x) * w m ^ 2 +
          W.b₆ * (w m ^ 2) ^ 2 =
        (x * w (m + 1) ^ 2 - w (m + 2) * w m) * w (m - 1) ^ 2 +
          w (m + 1) ^ 2 * (x * w (m - 1) ^ 2 - w m * w (m - 2)) ∧
      (p + w m ^ 2 * x) ^ 2 - 4 * (p * x) * w m ^ 2 = w (m + 1) ^ 2 * w (m - 1) ^ 2 := by
  intro w p
  have conserved := invariant (2 * y + W.a₁ * x + W.a₃) (W.Ψ₃.eval x) (slope W x) m positive
  have recurrence := window (2 * y + W.a₁ * x + W.a₃) (W.Ψ₃.eval x)
    (W.Ψ₃.eval x * slope W x - (2 * y + W.a₁ * x + W.a₃) ^ 4) m
  have squared := square equation
  have third := cubic (W := W) (x := x)
  change w (m + 2) * w (m - 1) ^ 2 + w (m - 2) * w (m + 1) ^ 2 =
    w m * (slope W x * (w (m + 1) * w (m - 1)) - (2 * y + W.a₁ * x + W.a₃) ^ 2 * w m ^ 2) at conserved
  change w (m + 2) * w (m - 2) =
    (2 * y + W.a₁ * x + W.a₃) ^ 2 * (w (m + 1) * w (m - 1)) - W.Ψ₃.eval x * w m ^ 2 at recurrence
  simp only [slope] at conserved
  refine ⟨?_, ?_, ?_⟩
  · simp only [p]
    linear_combination (x * w m) * conserved - w m ^ 2 * recurrence -
      (w (m + 1) * w (m - 1) * w m ^ 2 + x * w m ^ 4) * squared + w m ^ 4 * third
  · simp only [p]
    linear_combination (w m) * conserved - w m ^ 4 * squared
  · simp only [p]
    ring

variable (W x y) in
def Multiple (nonsingular : W.Nonsingular x y) (k : ℕ) : Prop :=
  ∃ t : K, t ≠ 0 ∧ t • (k • Point.some x y nonsingular).xRep =
    ![x * value W x y k ^ 2 - value W x y (k + 1) * value W x y (k - 1), value W x y k ^ 2]

theorem multiple (nonsingular : W.Nonsingular x y) (k : ℕ) : Multiple W x y nonsingular k := by
  suffices both : Multiple W x y nonsingular k ∧ Multiple W x y nonsingular (k + 1) from both.1
  induction k with
  | zero =>
    refine ⟨⟨1, one_ne_zero, ?_⟩, ⟨1, one_ne_zero, ?_⟩⟩
    · simp [value, Point.xRep_zero]
    · simp [value, Point.xRep_some]
  | succ k hypothesis =>
    refine ⟨hypothesis.2, ?_⟩
    obtain ⟨⟨t₀, nonzero₀, below⟩, ⟨t₁, nonzero₁, middle⟩⟩ := hypothesis
    set P := Point.some x y nonsingular
    obtain ⟨t, nonzero, relation⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x ((k + 1) • P) P
    rw [show (k + 1) • P + P = (k + 1 + 1) • P from (succ_nsmul P (k + 1)).symm,
      show (k + 1) • P - P = k • P by rw [succ_nsmul, add_sub_cancel_right]] at relation
    have identities := products nonsingular.1 (k + 1) (by lia)
    dsimp only at identities
    rw [show (k : ℤ) + 1 - 1 = k by ring, show (k : ℤ) + 1 - 2 = k - 1 by ring,
      show (k : ℤ) + 1 + 2 = k + 3 by ring, show (k : ℤ) + 1 + 1 = k + 2 by ring] at identities
    have p₀ := congrFun below 0
    have p₁ := congrFun below 1
    have q₀ := congrFun middle 0
    have q₁ := congrFun middle 1
    have r₀ := congrFun relation 0
    have r₁ := congrFun relation 1
    have r₂ := congrFun relation 2
    have base : P.xRep = ![x, 1] := Point.xRep_some _
    simp [Point.sym2x, addSubMap, base] at r₀ r₁ r₂
    simp at p₀ p₁ q₀ q₁
    rw [show (k : ℤ) + 1 + 1 = k + 2 by ring] at q₀
    obtain ⟨first, second, third⟩ := identities
    rw [← q₀, ← q₁] at first second third
    rw [← p₀] at first second
    rw [← p₁] at second third
    have nonzero' : (k • P).xRep 0 ≠ 0 ∨ (k • P).xRep 1 ≠ 0 := by
      by_contra vanish
      push Not at vanish
      exact Point.xRep_ne_zero (k • P) (by ext i; fin_cases i <;> simp [vanish.1, vanish.2])
    obtain ⟨abscissa, denominator⟩ := proportional (s := t * t₁ ^ 2) (r := t₀)
      (a₀ := ((k + 1 + 1) • P).xRep 0) (a₁ := ((k + 1 + 1) • P).xRep 1)
      (c₀ := x * value W x y (k + 2) ^ 2 - value W x y (k + 3) * value W x y (k + 1))
      (c₁ := value W x y (k + 2) ^ 2) nonzero'
      (by linear_combination t₁ ^ 2 * r₀ + first) (by linear_combination t₁ ^ 2 * r₁ + second)
      (by linear_combination t₁ ^ 2 * r₂ + third)
    refine ⟨t * t₁ ^ 2 / t₀, div_ne_zero (mul_ne_zero nonzero (pow_ne_zero 2 nonzero₁)) nonzero₀, ?_⟩
    ext i
    fin_cases i
    · simp only [Fin.zero_eta, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero]
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff nonzero₀, show (k : ℤ) + 1 + 1 = k + 2 by ring,
        show (k : ℤ) + 2 + 1 = k + 3 by ring, show (k : ℤ) + 2 - 1 = k + 1 by ring]
      linear_combination abscissa
    · simp only [Fin.mk_one, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero]
      push_cast
      rw [div_mul_eq_mul_div, div_eq_iff nonzero₀, show (k : ℤ) + 1 + 1 = k + 2 by ring]
      linear_combination denominator

theorem torsion_of_value (nonsingular : W.Nonsingular x y) {k : ℕ} (vanishes : value W x y k = 0) :
    k • Point.some x y nonsingular = 0 := by
  obtain ⟨t, nonzero, relation⟩ := multiple nonsingular k
  have second := congrFun relation 1
  simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, vanishes] at second
  cases point : k • Point.some x y nonsingular with
  | zero => rfl
  | some _ _ _ =>
    rw [point, Point.xRep_some] at second
    simp [nonzero] at second

omit [DecidableEq K] in
theorem value_parity (equation : W.Equation x y) (n : ℤ) :
    value W x y n = (W.preΨ n).eval x * if Even n then 2 * y + W.a₁ * x + W.a₃ else 1 := by
  have fourth : (2 * y + W.a₁ * x + W.a₃) ^ 4 = (W.Ψ₂Sq.eval x) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, square equation]
    simp [Ψ₂Sq]
  have last : W.Ψ₃.eval x * slope W x - (2 * y + W.a₁ * x + W.a₃) ^ 4 = W.preΨ₄.eval x := by
    rw [fourth]
    simp only [Ψ₃, preΨ₄, Ψ₂Sq, slope]
    simp
    linear_combination (-x ^ 2) * W.b_relation
  rw [value, last, normEDS, fourth, preΨ, ← Polynomial.coe_evalRingHom, map_preNormEDS]
  simp

omit [DecidableEq K] in
theorem value_odd (equation : W.Equation x y) {n : ℤ} (odd : Odd n) :
    value W x y n = (W.preΨ n).eval x := by
  rw [value_parity equation]
  simp only [Int.not_even_iff_odd.mpr odd, ↓reduceIte, mul_one]

omit [DecidableEq K] in
theorem value_even (equation : W.Equation x y) {n : ℤ} (even : Even n) :
    value W x y n = (W.preΨ n).eval x * (2 * y + W.a₁ * x + W.a₃) := by
  rw [value_parity equation]
  simp only [even, ↓reduceIte]

omit [DecidableEq K] in
theorem coordinates (equation : W.Equation x y) {k : ℕ} (odd : Odd k) :
    x * value W x y k ^ 2 - value W x y (k + 1) * value W x y (k - 1) = (W.Φ k).eval x ∧
      value W x y k ^ 2 = (W.ΨSq k).eval x := by
  have odd' : Odd (k : ℤ) := by exact_mod_cast odd
  have squared := square equation
  rw [value_odd equation odd', value_even equation odd'.add_one, value_even equation (odd'.sub_odd odd_one)]
  simp only [WeierstrassCurve.Φ, ΨSq, Int.not_even_iff_odd.mpr odd', ↓reduceIte, Ψ₂Sq]
  simp
  linear_combination (Polynomial.eval x (W.preΨ (k + 1)) * Polynomial.eval x (W.preΨ (k - 1))) * squared

theorem scaled (nonsingular : W.Nonsingular x y) {k : ℕ} (odd : Odd k) :
    ∃ t : K, t ≠ 0 ∧ t • (k • Point.some x y nonsingular).xRep = ![(W.Φ k).eval x, (W.ΨSq k).eval x] := by
  obtain ⟨t, nonzero, relation⟩ := multiple nonsingular k
  rw [(coordinates nonsingular.1 odd).1, (coordinates nonsingular.1 odd).2] at relation
  exact ⟨t, nonzero, relation⟩

theorem not_both (nonsingular : W.Nonsingular x y) {k : ℕ} (odd : Odd k)
    (first : (W.Φ k).eval x = 0) (second : (W.ΨSq k).eval x = 0) : False := by
  obtain ⟨t, nonzero, relation⟩ := scaled nonsingular odd
  rw [first, second] at relation
  refine Point.xRep_ne_zero (k • Point.some x y nonsingular) ?_
  have zero : t • (k • Point.some x y nonsingular).xRep = t • 0 := by
    rw [relation, smul_zero]
    ext i
    fin_cases i <;> rfl
  exact smul_right_injective _ nonzero zero

theorem root_of_torsion (nonsingular : W.Nonsingular x y) {k : ℕ} (odd : Odd k)
    (torsion : k • Point.some x y nonsingular = 0) : (W.preΨ k).eval x = 0 := by
  obtain ⟨t, nonzero, relation⟩ := scaled nonsingular odd
  have second := congrFun relation 1
  rw [torsion, Point.xRep_zero] at second
  have odd' : Odd (k : ℤ) := by exact_mod_cast odd
  simpa [ΨSq, Int.not_even_iff_odd.mpr odd'] using second.symm

theorem multiple_abscissa (nonsingular : W.Nonsingular x y) {k : ℕ} (odd : Odd k)
    (nonzero : (W.ΨSq k).eval x ≠ 0) :
    ∃ (y' : K) (nonsingular' : W.Nonsingular ((W.Φ k).eval x / (W.ΨSq k).eval x) y'),
      k • Point.some x y nonsingular = Point.some _ y' nonsingular' := by
  obtain ⟨t, unit, relation⟩ := scaled nonsingular odd
  have first := congrFun relation 0
  have second := congrFun relation 1
  cases point : k • Point.some x y nonsingular with
  | zero =>
    rw [point, ← Point.zero_def, Point.xRep_zero] at second
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, mul_zero] at second
    exact (nonzero second.symm).elim
  | some x' y' nonsingular' =>
    rw [point, Point.xRep_some] at first second
    simp only [Pi.smul_apply, smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_zero, mul_one] at first second
    have abscissa : x' = (W.Φ k).eval x / (W.ΨSq k).eval x := by
      rw [eq_div_iff nonzero, ← first, ← second]
      ring
    subst abscissa
    exact ⟨y', nonsingular', rfl⟩

theorem torsion_of_root (nonsingular : W.Nonsingular x y) {k : ℕ} (odd : Odd k)
    (root : (W.preΨ k).eval x = 0) : k • Point.some x y nonsingular = 0 :=
  torsion_of_value nonsingular (by rw [value_odd nonsingular.1 (by exact_mod_cast odd), root])

end Points

end Vjl.DivisionPolynomials
