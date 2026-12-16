/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace Schoof

open WeierstrassCurve Affine

abbrev curve {K : Type*} [CommRing K] (a b : K) : Affine K := ⟨0, 0, 0, a, b⟩

section Field

variable {K : Type*} [Field K] [DecidableEq K] (a b : K) [(curve a b).IsElliptic]

open Classical in
noncomputable def lift (finite : Bool) (x y : K) : (curve a b).Point :=
  if h : finite = true ∧ (curve a b).Equation x y then Point.mk h.2 else 0

variable {a b}

omit [DecidableEq K] [(curve a b).IsElliptic] in
theorem equation_iff {x y : K} : (curve a b).Equation x y ↔ y ^ 2 = x ^ 3 + a * x + b := by
  rw [Affine.equation_iff]
  simp

omit [DecidableEq K] in
theorem lift_false (x y : K) : lift a b false x y = 0 := by
  simp [lift]

omit [DecidableEq K] in
theorem lift_some {x y : K} (nonsingular : (curve a b).Nonsingular x y) :
    lift a b true x y = Point.some x y nonsingular := by
  simp [lift, nonsingular.1, Point.mk]

omit [DecidableEq K] in
theorem lift_of_some {x y w t : K} (nonsingular : (curve a b).Nonsingular x y) (abscissa : x = w)
    (ordinate : y = t) : Point.some x y nonsingular = lift a b true w t := by
  subst abscissa ordinate
  exact (lift_some nonsingular).symm

theorem lift_opposite {x y : K} (equation : (curve a b).Equation x y) :
    lift a b true x y + lift a b true x (-y) = 0 := by
  have other : (curve a b).Equation x (-y) := by
    rw [equation_iff] at equation ⊢
    linear_combination equation
  rw [lift_some ((equation_iff_nonsingular).mp equation), lift_some ((equation_iff_nonsingular).mp other)]
  exact Point.add_of_Y_eq rfl (by simp [negY])

theorem lift_chord {x y z v w t : K} (left : (curve a b).Equation x y) (right : (curve a b).Equation z v)
    (distinct : x ≠ z) (abscissa : (z - x) ^ 2 * (w + x + z) = (v - y) ^ 2)
    (ordinate : (z - x) * (t + y) = (v - y) * (x - w)) :
    lift a b true x y + lift a b true z v = lift a b true w t := by
  have nonzero : z - x ≠ 0 := sub_ne_zero.mpr (Ne.symm distinct)
  have nonzero' : x - z ≠ 0 := sub_ne_zero.mpr distinct
  rw [lift_some ((equation_iff_nonsingular).mp left), lift_some ((equation_iff_nonsingular).mp right),
    Point.add_of_X_ne distinct]
  have first : (curve a b).addX x z ((curve a b).slope x z y v) = w := by
    rw [slope_of_X_ne distinct]
    simp only [addX]
    field_simp
    linear_combination -abscissa
  refine lift_of_some _ first ?_
  simp only [addY, negAddY, negY, first]
  rw [slope_of_X_ne distinct]
  field_simp
  linear_combination ordinate

theorem lift_tangent {x y w t : K} (equation : (curve a b).Equation x y) (nonzero : y ≠ 0) (two : (2 : K) ≠ 0)
    (abscissa : (2 * y) ^ 2 * (w + x + x) = (3 * x ^ 2 + a) ^ 2)
    (ordinate : 2 * y * (t + y) = (3 * x ^ 2 + a) * (x - w)) :
    lift a b true x y + lift a b true x y = lift a b true w t := by
  have distinct : y ≠ (curve a b).negY x y := by
    simp only [negY]
    intro same
    exact nonzero (by
      have double : 2 * y = 0 := by linear_combination same
      exact (mul_eq_zero.mp double).resolve_left two)
  rw [lift_some ((equation_iff_nonsingular).mp equation), Point.add_self_of_Y_ne distinct]
  have denominator : y - (curve a b).negY x y = 2 * y := by simp only [negY]; ring
  have first : (curve a b).addX x x ((curve a b).slope x x y y) = w := by
    rw [slope_of_Y_ne rfl distinct, denominator]
    simp only [addX]
    field_simp
    linear_combination -abscissa
  refine lift_of_some _ first ?_
  simp only [addY, negAddY, negY, first]
  rw [slope_of_Y_ne rfl distinct, denominator]
  field_simp
  linear_combination -ordinate

end Field

section Ring

variable {R K : Type*} [CommRing R] [Field K] [DecidableEq K] (ev : R →+* K) (β : K) (a b : R)
  [(curve (ev a) (ev b)).IsElliptic]

noncomputable def image (finite : Bool) (x u : R) : (curve (ev a) (ev b)).Point :=
  lift (ev a) (ev b) finite (ev x) (ev u * β)

variable {ev β a b} {c x u z v w t : R}

omit [DecidableEq K] [(curve (ev a) (ev b)).IsElliptic] in
theorem image_equation (root : β ^ 2 = ev c) (holds : c * u ^ 2 = x ^ 3 + a * x + b) :
    (curve (ev a) (ev b)).Equation (ev x) (ev u * β) := by
  have mapped := congrArg ev holds
  simp only [map_mul, map_add, map_pow] at mapped
  rw [equation_iff]
  linear_combination mapped + ev u ^ 2 * root

omit [DecidableEq K] in
theorem image_false (x u : R) : image ev β a b false x u = 0 :=
  lift_false _ _

theorem image_opposite (root : β ^ 2 = ev c) (holds : c * u ^ 2 = x ^ 3 + a * x + b) (opposite : v = -u) :
    image ev β a b true x u + image ev β a b true x v = 0 := by
  subst opposite
  have sum := lift_opposite (image_equation root holds)
  simpa [image] using sum

theorem image_chord (root : β ^ 2 = ev c) (left : c * u ^ 2 = x ^ 3 + a * x + b)
    (right : c * v ^ 2 = z ^ 3 + a * z + b) (unit : IsUnit (z - x))
    (abscissa : (z - x) ^ 2 * (w + x + z) = c * (v - u) ^ 2)
    (ordinate : (z - x) * (t + u) = (v - u) * (x - w)) :
    image ev β a b true x u + image ev β a b true z v = image ev β a b true w t := by
  have distinct : ev x ≠ ev z := by
    intro same
    exact (unit.map ev).ne_zero (by rw [map_sub, same, sub_self])
  have first := congrArg ev abscissa
  have second := congrArg ev ordinate
  simp only [map_mul, map_add, map_sub, map_pow] at first second
  exact lift_chord (image_equation root left) (image_equation root right) distinct
    (by linear_combination first - (ev v - ev u) ^ 2 * root) (by linear_combination β * second)

theorem image_tangent (root : β ^ 2 = ev c) (holds : c * u ^ 2 = x ^ 3 + a * x + b) (unit : IsUnit (2 * c * u))
    (abscissa : (2 * c * u) ^ 2 * (w + x + x) = c * (3 * (x * x) + a) ^ 2)
    (ordinate : 2 * c * u * (t + u) = (3 * (x * x) + a) * (x - w)) :
    image ev β a b true x u + image ev β a b true x u = image ev β a b true w t := by
  have nonzero := (unit.map ev).ne_zero
  simp only [map_mul, map_ofNat] at nonzero
  have two : (2 : K) ≠ 0 := fun zero => nonzero (by rw [zero, zero_mul, zero_mul])
  have ordinate' : ev u ≠ 0 := fun zero => nonzero (by rw [zero, mul_zero])
  have root' : β ≠ 0 := by
    intro zero
    rw [zero, zero_pow two_ne_zero] at root
    exact nonzero (by rw [← root, mul_zero, zero_mul])
  have first := congrArg ev abscissa
  have second := congrArg ev ordinate
  simp only [map_mul, map_add, map_sub, map_pow, map_ofNat] at first second
  rw [← root] at first second
  refine lift_tangent (image_equation root holds) (mul_ne_zero ordinate' root') two ?_
    (by linear_combination second)
  exact mul_left_cancel₀ (pow_ne_zero 2 root') (by linear_combination first)

end Ring

end Schoof
