/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.Point
import Mathlib.FieldTheory.Finite.Basic
import NumberTheory.DivisionPolynomials

namespace Vjl.Frobenius

open WeierstrassCurve Affine

theorem residue_of_search {G : Type*} [AddCommGroup G] (frobenius : G →+ G)
    (injective : Function.Injective frobenius) (p trace : ℤ)
    {ℓ : ℕ} (prime : ℓ.Prime) {P : G} (nonzero : P ≠ 0) (torsion : ℓ • P = 0)
    (characteristic : frobenius (frobenius P) - trace • frobenius P + p • P = 0) {t : ℤ}
    (found : frobenius (frobenius P) + (p % ℓ) • P = t • frobenius P) : t % ℓ = trace % ℓ := by
  have multiple : (p - p % ℓ) • P = 0 := by
    obtain ⟨k, hk⟩ : (ℓ : ℤ) ∣ p - p % ℓ := Int.dvd_self_sub_emod
    rw [hk, mul_comm, mul_smul, natCast_zsmul, torsion, smul_zero]
  have vanishes : frobenius ((t - trace) • P) = 0 := by
    have step := characteristic
    rw [sub_smul] at multiple
    rw [map_zsmul, sub_smul]
    rw [sub_eq_zero] at multiple
    rw [multiple, ← found] at *
    abel_nf at step ⊢
    simpa using step
  have zero : (t - trace) • P = 0 := injective (by rw [vanishes, map_zero])
  have := Fact.mk prime
  have order : addOrderOf P = ℓ := addOrderOf_eq_prime torsion nonzero
  have divides : (ℓ : ℤ) ∣ t - trace := by
    rw [← order]
    exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr zero
  exact (Int.modEq_iff_dvd.mpr divides).symm

theorem zsmul_emod {G : Type*} [AddCommGroup G] {ℓ : ℕ} {Q : G} (zero : ℓ • Q = 0) (n : ℤ) :
    n • Q = (n % ℓ) • Q := by
  obtain ⟨k, hk⟩ : (ℓ : ℤ) ∣ n - n % ℓ := Int.dvd_self_sub_emod
  have multiple : (n - n % ℓ) • Q = 0 := by rw [hk, mul_comm, mul_smul, natCast_zsmul, zero, smul_zero]
  rwa [sub_smul, sub_eq_zero] at multiple

theorem exact_of_double {G : Type*} [AddCommGroup G] (frobenius : G →+ G) (p trace : ℤ)
    (double : ∀ P, 2 • (frobenius (frobenius P) - trace • frobenius P + p • P) = 0)
    {ℓ : ℕ} (odd : Odd ℓ) {P : G} (torsion : ℓ • P = 0) :
    frobenius (frobenius P) - trace • frobenius P + p • P = 0 := by
  obtain ⟨k, rfl⟩ := odd
  have multiple : (2 * k + 1) • (frobenius (frobenius P) - trace • frobenius P + p • P) = 0 := by
    rw [smul_add, smul_sub, ← map_nsmul, ← map_nsmul, smul_comm, ← map_nsmul, smul_comm, torsion]
    simp
  have even := double P
  rw [add_smul, mul_comm, mul_smul, even, smul_zero, zero_add, one_smul] at multiple
  exact multiple

theorem search_of_characteristic {G : Type*} [AddCommGroup G] (frobenius : G →+ G) (p trace : ℤ)
    {ℓ : ℕ} {P : G} (torsion : ℓ • P = 0)
    (characteristic : frobenius (frobenius P) - trace • frobenius P + p • P = 0) :
    frobenius (frobenius P) + (p % ℓ) • P = (trace % ℓ) • frobenius P := by
  have image : ℓ • frobenius P = 0 := by rw [← map_nsmul, torsion, map_zero]
  have step : frobenius (frobenius P) = trace • frobenius P - p • P := by
    rw [← sub_eq_zero, ← characteristic]
    abel
  rw [step, zsmul_emod torsion p, zsmul_emod image trace]
  abel

theorem rational_of_fixed {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [Algebra (ZMod p) K] {x : K}
    (fixed : x ^ p = x) : ∃ c : ZMod p, algebraMap (ZMod p) K c = x := by
  classical
  let f : Polynomial K := Polynomial.X ^ p - Polynomial.X
  have prime := (Fact.out : p.Prime)
  have nonzero : f ≠ 0 := Polynomial.X_pow_sub_X_ne_zero prime.one_lt
  have degree : f.natDegree = p := Polynomial.natDegree_X_pow_sub_X prime.one_lt
  let image : Finset K := Finset.univ.image (algebraMap (ZMod p) K)
  have inside : image ⊆ f.roots.toFinset := by
    intro y hy
    obtain ⟨c, -, rfl⟩ := Finset.mem_image.mp hy
    rw [Multiset.mem_toFinset, Polynomial.mem_roots nonzero]
    simp [f, ← map_pow, ZMod.pow_card]
  have size : image.card = p := by
    rw [Finset.card_image_of_injective _ (algebraMap (ZMod p) K).injective, Finset.card_univ, ZMod.card]
  have bound : f.roots.toFinset.card ≤ p :=
    (Multiset.toFinset_card_le _).trans ((Polynomial.card_roots' f).trans degree.le)
  have equal : image = f.roots.toFinset := Finset.eq_of_subset_of_card_le inside (by rw [size]; exact bound)
  have member : x ∈ image := by
    rw [equal, Multiset.mem_toFinset, Polynomial.mem_roots nonzero]
    simp [f, fixed]
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp member
  exact ⟨c, hc⟩

section Curve

variable {p : ℕ} [Fact p.Prime] (W : Affine (ZMod p)) (K : Type*) [Field K] [Algebra (ZMod p) K]
  [DecidableEq K]

noncomputable def frobenius : (W⁄K).Point →+ (W⁄K).Point :=
  Affine.Point.map (W' := W) (FiniteField.frobeniusAlgHom (ZMod p) K)

theorem frobenius_injective : Function.Injective (frobenius W K) :=
  Affine.Point.map_injective _

theorem frobenius_some {x y : K} (h : (W⁄K).Nonsingular x y) :
    ∃ h', frobenius W K (Point.some x y h) = Point.some (x ^ p) (y ^ p) h' := by
  refine ⟨?_, ?_⟩
  · simpa [ZMod.card] using (W.baseChange_nonsingular (FiniteField.frobeniusAlgHom (ZMod p) K).injective x y).mpr h
  · simp [frobenius, Affine.Point.map_some, ZMod.card]

theorem fixed_iff_rational (P : (W⁄K).Point) :
    frobenius W K P = P ↔ ∃ Q : (W⁄(ZMod p)).Point, Point.map (W' := W) (Algebra.ofId (ZMod p) K) Q = P := by
  constructor
  · intro fixed
    cases P with
    | zero => exact ⟨0, rfl⟩
    | some x y h =>
      obtain ⟨h', image⟩ := frobenius_some W K h
      rw [image, Point.some.injEq] at fixed
      obtain ⟨c, rfl⟩ := rational_of_fixed fixed.1
      obtain ⟨d, rfl⟩ := rational_of_fixed fixed.2
      exact ⟨.some c d ((W.baseChange_nonsingular (Algebra.ofId (ZMod p) K).injective c d).mp h), rfl⟩
  · rintro ⟨Q, rfl⟩
    cases Q with
    | zero => rfl
    | some c d h =>
      obtain ⟨h', image⟩ := frobenius_some W K ((W.baseChange_nonsingular (Algebra.ofId (ZMod p) K).injective c d).mpr h)
      rw [Point.map_some]
      rw [image, Point.some.injEq]
      exact ⟨by simp [Algebra.ofId_apply, ← map_pow, ZMod.pow_card],
        by simp [Algebra.ofId_apply, ← map_pow, ZMod.pow_card]⟩

theorem residue_of_root (trace : ℤ)
    (characteristic : ∀ P, frobenius W K (frobenius W K P) - trace • frobenius W K P + (p : ℤ) • P = 0)
    {ℓ : ℕ} (prime : ℓ.Prime) (odd : Odd ℓ) {x y : K} (nonsingular : (W⁄K).Nonsingular x y)
    (root : ((W⁄K).preΨ ℓ).eval x = 0) {t : ℤ}
    (found : frobenius W K (frobenius W K (Point.some x y nonsingular)) +
      ((p : ℤ) % ℓ) • Point.some x y nonsingular = t • frobenius W K (Point.some x y nonsingular)) :
    t % ℓ = trace % ℓ :=
  residue_of_search (frobenius W K) (frobenius_injective W K) p trace prime
    (Point.some_ne_zero nonsingular) (Vjl.DivisionPolynomials.torsion_of_root nonsingular odd root)
    (characteristic _) found

end Curve

end Vjl.Frobenius
