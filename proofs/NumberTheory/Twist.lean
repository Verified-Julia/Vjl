/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point

namespace Vjl.Twist

open WeierstrassCurve Affine

def short {F : Type*} [CommRing F] (A B : F) : Affine F :=
  ⟨0, 0, 0, A, B⟩

section Short

variable {F : Type*} [CommRing F] (A B : F)

@[simp] theorem short_a₁ : (short A B).a₁ = 0 := rfl
@[simp] theorem short_a₂ : (short A B).a₂ = 0 := rfl
@[simp] theorem short_a₃ : (short A B).a₃ = 0 := rfl
@[simp] theorem short_a₄ : (short A B).a₄ = A := rfl
@[simp] theorem short_a₆ : (short A B).a₆ = B := rfl

theorem nonsingular_short (x y : F) :
    (short A B).Nonsingular x y ↔ y ^ 2 = x ^ 3 + A * x + B ∧ (3 * x ^ 2 + A ≠ 0 ∨ 2 * y ≠ 0) := by
  rw [nonsingular_iff', equation_iff]
  simp only [short_a₁, short_a₂, short_a₃, short_a₄, short_a₆, zero_mul, mul_zero, add_zero, zero_sub,
    neg_ne_zero]

theorem negY_short (x y : F) : (short A B).negY x y = -y := by
  simp [negY]

end Short

structure Scaling {F₁ F₂ : Type*} [Field F₁] [Field F₂] (σ : F₁ →+* F₂) (u : F₂) (A₁ B₁ : F₁) (A₂ B₂ : F₂) :
    Prop where
  unit : u ≠ 0
  first : σ A₁ = u ^ 4 * A₂
  second : σ B₁ = u ^ 6 * B₂

section Map

variable {F₁ F₂ : Type*} [Field F₁] [Field F₂] {σ : F₁ →+* F₂} {u : F₂} {A₁ B₁ : F₁} {A₂ B₂ : F₂}

theorem Scaling.nonsingular (s : Scaling σ u A₁ B₁ A₂ B₂) {x y : F₁} (h : (short A₁ B₁).Nonsingular x y) :
    (short A₂ B₂).Nonsingular (σ x / u ^ 2) (σ y / u ^ 3) := by
  have unit := s.unit
  rw [nonsingular_short] at h ⊢
  obtain ⟨equation, regular⟩ := h
  have image := congrArg σ equation
  simp only [map_pow, map_add, map_mul, s.first, s.second] at image
  refine ⟨?_, ?_⟩
  · field_simp
    linear_combination image
  · rcases regular with tangent | ordinate
    · left
      intro zero
      refine tangent (σ.injective ?_)
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, s.first]
      field_simp at zero
      linear_combination zero
    · right
      intro zero
      refine ordinate (σ.injective ?_)
      simp only [map_mul, map_ofNat, map_zero]
      field_simp at zero
      linear_combination zero

noncomputable def Scaling.point (s : Scaling σ u A₁ B₁ A₂ B₂) : (short A₁ B₁).Point → (short A₂ B₂).Point
  | .zero => 0
  | .some _ _ h => .some _ _ (s.nonsingular h)

theorem Scaling.point_zero (s : Scaling σ u A₁ B₁ A₂ B₂) : s.point 0 = 0 :=
  rfl

theorem Scaling.point_some (s : Scaling σ u A₁ B₁ A₂ B₂) {x y : F₁} (h : (short A₁ B₁).Nonsingular x y) :
    s.point (.some x y h) = .some _ _ (s.nonsingular h) :=
  rfl

theorem Scaling.nonsingular_of_image (s : Scaling σ u A₁ B₁ A₂ B₂) {x y : F₁}
    (h : (short A₂ B₂).Nonsingular (σ x / u ^ 2) (σ y / u ^ 3)) : (short A₁ B₁).Nonsingular x y := by
  have unit := s.unit
  rw [nonsingular_short] at h ⊢
  obtain ⟨equation, regular⟩ := h
  refine ⟨σ.injective ?_, ?_⟩
  · simp only [map_pow, map_add, map_mul, s.first, s.second]
    field_simp at equation
    linear_combination equation
  · rcases regular with tangent | ordinate
    · left
      intro zero
      have image := congrArg σ zero
      simp only [map_add, map_mul, map_pow, map_ofNat, map_zero, s.first] at image
      refine tangent ?_
      field_simp
      linear_combination image
    · right
      intro zero
      have image := congrArg σ zero
      simp only [map_mul, map_ofNat, map_zero] at image
      refine ordinate ?_
      field_simp
      linear_combination image

theorem Scaling.point_injective (s : Scaling σ u A₁ B₁ A₂ B₂) : Function.Injective s.point := by
  have unit := s.unit
  rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩) equal
  · rfl
  · exact absurd equal (by simp [Scaling.point])
  · exact absurd equal (by simp [Scaling.point])
  · simp only [Scaling.point, Point.some.injEq] at equal
    obtain ⟨first, second⟩ := equal
    field_simp at first second
    simp only [Point.some.injEq]
    exact ⟨σ.injective first, σ.injective second⟩

variable [DecidableEq F₁] [DecidableEq F₂]

theorem Scaling.slope (s : Scaling σ u A₁ B₁ A₂ B₂) {x₁ x₂ y₁ y₂ : F₁}
    (h₁ : (short A₁ B₁).Nonsingular x₁ y₁) (h₂ : (short A₁ B₁).Nonsingular x₂ y₂)
    (hxy : ¬(x₁ = x₂ ∧ y₁ = (short A₁ B₁).negY x₂ y₂)) :
    (short A₂ B₂).slope (σ x₁ / u ^ 2) (σ x₂ / u ^ 2) (σ y₁ / u ^ 3) (σ y₂ / u ^ 3) =
      σ ((short A₁ B₁).slope x₁ x₂ y₁ y₂) / u := by
  have unit := s.unit
  by_cases hx : x₁ = x₂
  · have hy : y₁ ≠ (short A₁ B₁).negY x₂ y₂ := fun hy => hxy ⟨hx, hy⟩
    have same := Y_eq_of_Y_ne h₁.1 h₂.1 hx hy
    subst hx same
    rw [negY_short] at hy
    have double : y₁ + y₁ ≠ 0 := fun zero => hy (eq_neg_of_add_eq_zero_left zero)
    have double' : σ y₁ + σ y₁ ≠ 0 := by
      rw [← map_add]
      exact fun zero => double (σ.injective (by rw [zero, map_zero]))
    rw [slope_of_Y_ne (W := short A₂ B₂) rfl (by
      rw [negY_short]
      intro equal
      field_simp at equal
      exact double' (by linear_combination equal)),
      slope_of_Y_ne (W := short A₁ B₁) rfl (by rw [negY_short]; exact hy)]
    simp only [short_a₁, short_a₂, short_a₄, negY_short, map_div₀, map_sub, map_add, map_mul, map_pow,
      map_ofNat, map_neg, map_zero, s.first]
    field_simp
    ring
  · have hx' : σ x₁ - σ x₂ ≠ 0 := by
      rw [← map_sub]
      exact fun zero => hx (sub_eq_zero.mp (σ.injective (by rw [zero, map_zero])))
    rw [slope_of_X_ne hx, slope_of_X_ne (by
      intro equal
      field_simp at equal
      exact hx' (sub_eq_zero.mpr equal))]
    simp only [map_div₀, map_sub]
    have hx'' : x₁ - x₂ ≠ 0 := sub_ne_zero.mpr hx
    field_simp

noncomputable def Scaling.map (s : Scaling σ u A₁ B₁ A₂ B₂) : (short A₁ B₁).Point →+ (short A₂ B₂).Point where
  toFun := s.point
  map_zero' := rfl
  map_add' := by
    have unit := s.unit
    rintro (_ | ⟨x₁, y₁, h₁⟩) (_ | ⟨x₂, y₂, h₂⟩)
    · rfl
    · simp only [← Point.zero_def, zero_add, s.point_zero]
    · simp only [← Point.zero_def, add_zero, s.point_zero]
    · by_cases hxy : x₁ = x₂ ∧ y₁ = (short A₁ B₁).negY x₂ y₂
      · obtain ⟨hx, hy⟩ := hxy
        rw [Point.add_of_Y_eq hx hy, s.point_zero, s.point_some, s.point_some]
        refine (Point.add_of_Y_eq (by rw [hx]) ?_).symm
        rw [hy, negY_short, negY_short, map_neg, neg_div]
      · have hxy' : ¬(σ x₁ / u ^ 2 = σ x₂ / u ^ 2 ∧
            σ y₁ / u ^ 3 = (short A₂ B₂).negY (σ x₂ / u ^ 2) (σ y₂ / u ^ 3)) := by
          rintro ⟨hx, hy⟩
          refine hxy ⟨σ.injective ?_, σ.injective ?_⟩
          · field_simp at hx
            exact hx
          · rw [negY_short] at hy ⊢
            field_simp at hy
            rw [map_neg]
            exact hy
        rw [Point.add_some hxy, s.point_some, s.point_some, s.point_some, Point.add_some hxy']
        simp only [Point.some.injEq, s.slope h₁ h₂ hxy]
        constructor
        · simp only [addX, short_a₁, short_a₂, map_sub, map_add, map_pow, map_mul, map_zero]
          field_simp
          ring
        · simp only [addY, negAddY, addX, negY_short, short_a₁, short_a₂, map_sub, map_add, map_pow, map_mul,
            map_zero, map_neg]
          field_simp
          ring

theorem Scaling.map_injective (s : Scaling σ u A₁ B₁ A₂ B₂) : Function.Injective s.map :=
  s.point_injective

theorem Scaling.map_eq_zero (s : Scaling σ u A₁ B₁ A₂ B₂) {P : (short A₁ B₁).Point} (zero : s.map P = 0) :
    P = 0 :=
  s.map_injective (zero.trans (map_zero s.map).symm)

theorem Scaling.map_some (s : Scaling σ u A₁ B₁ A₂ B₂) {x y : F₁} (h : (short A₁ B₁).Nonsingular x y) :
    s.map (.some x y h) = .some _ _ (s.nonsingular h) :=
  rfl

end Map

end Vjl.Twist
