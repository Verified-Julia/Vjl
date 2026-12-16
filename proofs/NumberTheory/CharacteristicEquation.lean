/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import NumberTheory.Characteristic

namespace Vjl.Characteristic

open Polynomial WeierstrassCurve Affine Vjl.Heights Vjl.Twist

attribute [local instance] decidableRatFunc

def combination {G : Type*} [AddCommGroup G] (φ : G →+ G) (t q : ℤ) : G →+ G :=
  φ.comp φ - t • φ + q • AddMonoidHom.id G

theorem combination_apply {G : Type*} [AddCommGroup G] (φ : G →+ G) (t q : ℤ) (A : G) :
    combination φ t q A = φ (φ A) - t • φ A + q • A :=
  rfl

theorem two_ne_zero_of_half {p m : ℕ} [Fact p.Prime] (half : p = 2 * m + 1) (R : Type*) [Ring R] [CharP R p] :
    (2 : R) ≠ 0 := by
  intro zero
  have cast : ((2 : ℕ) : R) = 0 := by exact_mod_cast zero
  have divides := (CharP.cast_eq_zero_iff R p 2).mp cast
  have := Nat.le_of_dvd (by lia) divides
  have := (Fact.out : p.Prime).two_le
  lia

theorem mem_range_of_root {K Ω : Type*} [Field K] [IsAlgClosed K] [Field Ω] (f : K →+* Ω) {q : K[X]}
    (nonzero : q ≠ 0) {z : Ω} (root : q.eval₂ f z = 0) : ∃ r, f r = z := by
  have roots := roots_map_of_injective_of_card_eq_natDegree f.injective
    (IsAlgClosed.card_roots_eq_natDegree (p := q))
  have member : z ∈ (q.map f).roots :=
    (mem_roots ((Polynomial.map_ne_zero_iff f.injective).mpr nonzero)).mpr (by rw [IsRoot, eval_map]; exact root)
  rw [← roots, Multiset.mem_map] at member
  obtain ⟨r, -, value⟩ := member
  exact ⟨r, value⟩

section Transfer

variable {p : ℕ} [Fact p.Prime] (a b : ZMod p) (m : ℕ)

noncomputable def trace : ℤ :=
  (p : ℤ) + 1 - (1 + ∑ x : ZMod p, weight a b m 1 x : ℕ)

variable {m} {Ω : Type*} [Field Ω] [CharP Ω p] (g : ZMod p →+* Ω)

theorem frobenius_scaling : Scaling (frobenius Ω p) 1 (g a) (g b) (g a) (g b) where
  unit := one_ne_zero
  first := by rw [frobenius_def, ← map_pow, ZMod.pow_card, one_pow, one_mul]
  second := by rw [frobenius_def, ← map_pow, ZMod.pow_card, one_pow, one_mul]

variable [DecidableEq Ω]

theorem relation_of_generic [(short a b).IsElliptic] (half : p = 2 * m + 1) {x₁ y₁ : Ω}
    (h : (short (g a) (g b)).Nonsingular x₁ y₁) (generic : ∀ f : (ZMod p)[X], f ≠ 0 → f.eval₂ g x₁ ≠ 0) :
    2 • combination (frobenius_scaling a b g).map (trace a b m) p (.some x₁ y₁ h) = 0 := by
  have := neZero_two (p := p) half
  set φ₀ : (ZMod p)[X] →+* Ω := eval₂RingHom g x₁ with hφ₀
  have injective : Function.Injective φ₀ :=
    (injective_iff_map_eq_zero φ₀).mpr fun f zero => by_contra fun nonzero => generic f nonzero zero
  set σ₁ : RatFunc (ZMod p) →+* Ω :=
    RatFunc.liftRingHom φ₀ (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ injective) with hσ₁
  have value : ∀ f : (ZMod p)[X], σ₁ (ι f) = f.eval₂ g x₁ := by
    intro f
    rw [hσ₁, RatFunc.liftRingHom_apply, RatFunc.num_algebraMap, RatFunc.denom_algebraMap, map_one, div_one]
    rfl
  have equation := ((nonsingular_short _ _ _ _).mp h).1
  have cubic₁ : σ₁ (c a b) = y₁ ^ 2 := by
    rw [c, value, equation]
    simp [cubic]
  have variable₁ : σ₁ RatFunc.X = x₁ := by
    rw [← RatFunc.algebraMap_X, value, eval₂_X]
  have constant₁ : ∀ r, σ₁ (ι (C r)) = g r := fun r => by rw [value, eval₂_C]
  have unit : y₁ ≠ 0 := by
    rintro rfl
    refine generic (cubic a b) (cubic_monic a b).ne_zero ?_
    rw [← value, ← c, cubic₁]
    ring
  have j : Scaling σ₁ y₁ (ι (C a) * c a b ^ 2) (ι (C b) * c a b ^ 3) (g a) (g b) :=
    ⟨unit, by rw [map_mul, map_pow, constant₁, cubic₁]; ring,
      by rw [map_mul, map_pow, constant₁, cubic₁]; ring⟩
  set e := frobenius_endo (a := a) (b := b) p half (ZMod.pow_card a) (ZMod.pow_card b) with he
  have point : j.map (sign_odd a b (one_pow 2)).point = .some x₁ y₁ h := by
    rw [Odd.point, j.map_some]
    simp only [Point.some.injEq, map_mul, map_pow, cubic₁, variable₁, map_one]
    constructor <;> field_simp
  have commute : ∀ A, j.map (e.map A) = (frobenius_scaling a b g).map (j.map A) := by
    rintro (_ | ⟨X, Y, hA⟩)
    · rfl
    · rw [e.map_some, j.map_some, j.map_some, Scaling.map_some]
      simp only [Point.some.injEq, map_div₀, map_pow, frobenius_def, cubic₁, one_pow, div_one]
      have power : y₁ ^ p = y₁ * (y₁ ^ 2) ^ m := (congrArg (y₁ ^ ·) half).trans (by ring)
      constructor
      · field_simp
        rw [power]
        ring
      · field_simp
        rw [power]
        ring
  have relation := congrArg j.map (generic_relation a b half)
  simp only [map_nsmul, map_sub, map_add, map_zsmul, map_zero, commute, point] at relation
  exact relation

end Transfer

section Closed

variable {p : ℕ} [Fact p.Prime] (a b : ZMod p) {m : ℕ} {K : Type*} [Field K] [DecidableEq K] [IsAlgClosed K]
  [CharP K p] (gK : ZMod p →+* K)

theorem characteristic_of_extension [(short a b).IsElliptic] (half : p = 2 * m + 1) {Ω : Type*} [Field Ω]
    [DecidableEq Ω] [CharP Ω p] (fΩ : K →+* Ω) (x y : Ω)
    (equation : y ^ 2 = x ^ 3 + fΩ (gK a) * x + fΩ (gK b))
    (transcendental : ∀ q : K[X], q ≠ 0 → q.eval₂ fΩ x ≠ 0) (P : (short (gK a) (gK b)).Point) :
    2 • combination (frobenius_scaling a b gK).map (trace a b m) p P = 0 := by
  set g : ZMod p →+* Ω := fΩ.comp gK with hg
  have i : Scaling fΩ 1 (gK a) (gK b) (g a) (g b) :=
    ⟨one_ne_zero, by rw [one_pow, one_mul]; rfl, by rw [one_pow, one_mul]; rfl⟩
  have commute : ∀ A, (frobenius_scaling a b g).map (i.map A) = i.map ((frobenius_scaling a b gK).map A) := by
    rintro (_ | ⟨X, Y, hA⟩)
    · rfl
    · rw [i.map_some, Scaling.map_some, Scaling.map_some, i.map_some]
      simp only [frobenius_def, one_pow, div_one, map_pow]
  have transfer : ∀ A, combination (frobenius_scaling a b g).map (trace a b m) p (i.map A) =
      i.map (combination (frobenius_scaling a b gK).map (trace a b m) p A) := by
    intro A
    simp only [combination_apply, commute, map_sub, map_add, map_zsmul]
  have evaluation : ∀ (f : (ZMod p)[X]) (z : Ω), f.eval₂ g z = (f.map gK).eval₂ fΩ z := by
    intro f z
    rw [eval₂_map]
  have preimage : ∀ {x₁ y₁ : Ω} (h₁ : (short (g a) (g b)).Nonsingular x₁ y₁),
      (¬∀ f : (ZMod p)[X], f ≠ 0 → f.eval₂ g x₁ ≠ 0) → ∃ D, i.map D = .some x₁ y₁ h₁ := by
    intro x₁ y₁ h₁ algebraic
    push Not at algebraic
    obtain ⟨f, nonzero, root⟩ := algebraic
    rw [evaluation] at root
    obtain ⟨x₀, rfl⟩ := mem_range_of_root fΩ ((Polynomial.map_ne_zero_iff gK.injective).mpr nonzero) root
    have curve := ((nonsingular_short _ _ _ _).mp h₁).1
    have ordinate : (X ^ 2 - C (x₀ ^ 3 + gK a * x₀ + gK b) : K[X]).eval₂ fΩ y₁ = 0 := by
      rw [eval₂_sub, eval₂_pow, eval₂_X, eval₂_C, curve]
      simp only [hg, RingHom.comp_apply, map_add, map_mul, map_pow, sub_self]
    obtain ⟨y₀, rfl⟩ := mem_range_of_root fΩ (monic_X_pow_sub_C _ two_ne_zero).ne_zero ordinate
    have h₀ := i.nonsingular_of_image (x := x₀) (y := y₀) (by simpa using h₁)
    refine ⟨.some x₀ y₀ h₀, ?_⟩
    rw [i.map_some]
    simp
  have generic : ∀ f : (ZMod p)[X], f ≠ 0 → f.eval₂ g x ≠ 0 := by
    intro f nonzero
    rw [evaluation]
    exact transcendental _ ((Polynomial.map_ne_zero_iff gK.injective).mpr nonzero)
  have unit : y ≠ 0 := by
    rintro rfl
    refine transcendental (X ^ 3 + C (gK a) * X + C (gK b)) (by
      have monic : (X ^ 3 + C (gK a) * X + C (gK b) : K[X]).Monic := by monicity!
      exact monic.ne_zero) ?_
    simp only [eval₂_add, eval₂_mul, eval₂_pow, eval₂_X, eval₂_C]
    rw [← equation]
    ring
  have hG : (short (g a) (g b)).Nonsingular x y :=
    (nonsingular_short _ _ _ _).mpr ⟨equation, Or.inr (mul_ne_zero (two_ne_zero_of_half half Ω) unit)⟩
  have outside : ∀ D, i.map D ≠ .some x y hG := by
    rintro (_ | ⟨x₀, y₀, h₀⟩) equal
    · exact Point.some_ne_zero hG equal.symm
    · rw [i.map_some] at equal
      simp only [Point.some.injEq, one_pow, div_one] at equal
      refine transcendental (X - C x₀) (X_sub_C_ne_zero x₀) ?_
      simp only [eval₂_sub, eval₂_X, eval₂_C, equal.1, sub_self]
  have first := relation_of_generic a b g half hG generic
  rcases sum : (Point.some x y hG + i.map P) with _ | ⟨x₁, y₁, h₁⟩
  · refine absurd ?_ (outside (-P))
    rw [map_neg]
    exact (eq_neg_of_add_eq_zero_left sum).symm
  · by_cases generic₁ : ∀ f : (ZMod p)[X], f ≠ 0 → f.eval₂ g x₁ ≠ 0
    · have second := relation_of_generic a b g half h₁ generic₁
      rw [← sum, map_add, smul_add, first, zero_add, transfer, ← map_nsmul] at second
      exact i.map_eq_zero second
    · obtain ⟨D, image⟩ := preimage h₁ generic₁
      refine absurd ?_ (outside (D - P))
      rw [map_sub, image, ← sum]
      abel

theorem characteristic_two [(short a b).IsElliptic] (half : p = 2 * m + 1) (P : (short (gK a) (gK b)).Point) :
    2 • combination (frobenius_scaling a b gK).map (trace a b m) p P = 0 := by
  classical
  have : CharP (AlgebraicClosure (RatFunc K)) p :=
    charP_of_injective_ringHom ((algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))).comp
      (algebraMap K (RatFunc K))).injective p
  obtain ⟨y, equation⟩ := IsAlgClosed.exists_pow_nat_eq
    ((algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X) ^ 3 +
      ((algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))).comp (algebraMap K (RatFunc K))) (gK a) *
        algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X +
      ((algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))).comp (algebraMap K (RatFunc K))) (gK b))
    (n := 2) two_pos
  refine characteristic_of_extension a b gK half
    ((algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))).comp (algebraMap K (RatFunc K)))
    (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K)) RatFunc.X) y equation ?_ P
  intro q nonzero zero
  rw [← hom_eval₂, ← aeval_def, RatFunc.aeval_X_left_eq_algebraMap] at zero
  exact RatFunc.algebraMap_ne_zero nonzero
    ((injective_iff_map_eq_zero _).mp (algebraMap (RatFunc K) (AlgebraicClosure (RatFunc K))).injective _ zero)

end Closed

section Count

variable {p : ℕ} [Fact p.Prime] (a b : ZMod p) {m : ℕ}

theorem roots_count (half : p = 2 * m + 1) (v : ZMod p) :
    (Finset.univ.filter fun y : ZMod p => y ^ 2 = v).card = if v = 0 then 1 else if v ^ m = 1 then 2 else 0 := by
  have halves : p / 2 = m := by lia
  have two := two_ne_zero_of_half half (ZMod p)
  split_ifs with zero residue
  · have single : (Finset.univ.filter fun y : ZMod p => y ^ 2 = v) = {0} := by
      ext y
      simp [zero]
    rw [single, Finset.card_singleton]
  · obtain ⟨r, square⟩ := (ZMod.euler_criterion p zero).mpr (by rw [halves]; exact residue)
    have nonzero : r ≠ 0 := by
      rintro rfl
      exact zero (by rw [square, mul_zero])
    have pair : (Finset.univ.filter fun y : ZMod p => y ^ 2 = v) = {r, -r} := by
      ext y
      rw [square, ← pow_two]
      simp [sq_eq_sq_iff_eq_or_eq_neg]
    rw [pair, Finset.card_pair]
    intro equal
    refine nonzero ((mul_eq_zero.mp ?_).resolve_left two)
    linear_combination equal
  · refine Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ equal => residue ?_)
    rw [← halves]
    exact (ZMod.euler_criterion p zero).mp ⟨y, by rw [← equal, pow_two]⟩

theorem card_points [(short a b).IsElliptic] (half : p = 2 * m + 1) :
    Nat.card (short a b).Point = 1 + ∑ x : ZMod p, weight a b m 1 x := by
  classical
  rw [Nat.card_congr (short a b).pointEquiv]
  change Nat.card (Option {xy : ZMod p × ZMod p // (short a b).Equation xy.1 xy.2}) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_option, Fintype.card_subtype, Finset.card_filter, ← Finset.univ_product_univ,
    Finset.sum_product, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun x _ => ?_
  rw [← Finset.card_filter]
  have equation : ∀ y, (short a b).Equation x y ↔ y ^ 2 = (cubic a b).eval x := by
    intro y
    rw [equation_iff]
    simp [cubic]
  simp only [equation]
  rw [roots_count half]
  rfl

theorem trace_eq [(short a b).IsElliptic] (half : p = 2 * m + 1) :
    trace a b m = (p : ℤ) + 1 - Nat.card (short a b).Point := by
  rw [trace, card_points a b half]

end Count

end Vjl.Characteristic
