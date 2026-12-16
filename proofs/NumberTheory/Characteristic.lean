/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.FieldTheory.RatFunc.IntermediateField
import Mathlib.FieldTheory.RatFunc.Degree
import Mathlib.FieldTheory.Relrank
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.LegendreSymbol.Basic
import NumberTheory.Heights
import NumberTheory.Twist

namespace Vjl.Characteristic

open Polynomial WeierstrassCurve Affine Vjl.Heights Vjl.Twist

noncomputable local instance decidableRatFunc {k : Type*} [Field k] : DecidableEq (RatFunc k) :=
  Classical.decEq _

section Generic

variable {k : Type*} [Field k] (a b : k)

noncomputable def cubic : k[X] :=
  X ^ 3 + C a * X + C b

noncomputable abbrev ι : k[X] →+* RatFunc k :=
  algebraMap k[X] (RatFunc k)

noncomputable def c : RatFunc k :=
  ι (cubic a b)

noncomputable abbrev twist : Affine (RatFunc k) :=
  short (ι (C a) * c a b ^ 2) (ι (C b) * c a b ^ 3)

theorem cubic_monic : (cubic a b).Monic := by
  unfold cubic
  monicity!

theorem natDegree_cubic : (cubic a b).natDegree = 3 := by
  unfold cubic
  compute_degree!

theorem c_ne_zero : c a b ≠ 0 :=
  RatFunc.algebraMap_ne_zero (cubic_monic a b).ne_zero

noncomputable def coordinates (A : (twist a b).Point) : Fin 2 → RatFunc k :=
  ![A.xRep 0, c a b * A.xRep 1]

noncomputable def rep : (twist a b).Point → Fin 2 → k[X]
  | .zero => ![1, 0]
  | .some X _ _ => ![(X / c a b).num, (X / c a b).denom]

noncomputable def height (A : (twist a b).Point) : ℕ :=
  degree (rep a b A)

theorem degree_pair (n d : k[X]) : degree ![n, d] = max n.natDegree d.natDegree := by
  have pair : (Finset.univ : Finset (Fin 2)) = {0, 1} := by
    ext i
    fin_cases i <;> simp
  rw [Heights.degree, pair, Finset.sup_insert, Finset.sup_singleton]
  rfl

theorem primitive_of_coprime {n d : k[X]} (coprime : IsCoprime n d) : Primitive ![n, d] := by
  obtain ⟨u, v, combination⟩ := coprime
  refine (Ideal.eq_top_iff_one _).mpr ?_
  rw [← combination]
  exact Ideal.add_mem _ (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨0, rfl⟩))
    (Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨1, rfl⟩))

theorem represents (A : (twist a b).Point) : Represents ι (rep a b A) (coordinates a b A) := by
  rcases A with _ | ⟨X, Y, h⟩
  · refine ⟨primitive_of_coprime isCoprime_one_left, 1, one_ne_zero, ?_⟩
    ext i
    fin_cases i <;> simp [coordinates, rep, ← Point.zero_def]
  · have nonzero := c_ne_zero a b
    have denominator : ι (X / c a b).denom ≠ 0 := RatFunc.algebraMap_ne_zero (RatFunc.denom_ne_zero _)
    have quotient := RatFunc.num_div_denom (X / c a b)
    refine ⟨primitive_of_coprime (RatFunc.isCoprime_num_denom _), ι (X / c a b).denom / c a b,
      div_ne_zero denominator nonzero, ?_⟩
    ext i
    fin_cases i
    · simp only [coordinates, rep, Point.xRep_some, Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero,
        smul_eq_mul, Function.comp_apply]
      rw [div_eq_iff denominator] at quotient
      rw [quotient]
      field_simp
    · simp only [coordinates, rep, Point.xRep_some, Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one,
        Matrix.cons_val_zero, smul_eq_mul, Function.comp_apply, mul_one]
      field_simp

theorem height_eq {A : (twist a b).Point} {v : Fin 2 → k[X]} (r : Represents ι v (coordinates a b A)) :
    height a b A = degree v :=
  (represents a b A).degree_eq ι (RatFunc.algebraMap_injective k) r

theorem height_le {A : (twist a b).Point} {w : Fin 2 → k[X]} {d : RatFunc k} (unit : d ≠ 0)
    (r : d • coordinates a b A = ι ∘ w) : height a b A ≤ degree w :=
  (represents a b A).degree_le ι (RatFunc.algebraMap_injective k) unit r

theorem height_zero : height a b 0 = 0 := by
  simp [height, rep, degree_pair]

theorem height_some {X Y : RatFunc k} (h : (twist a b).Nonsingular X Y) :
    height a b (.some X Y h) = max (X / c a b).num.natDegree (X / c a b).denom.natDegree :=
  degree_pair _ _

theorem sym2_coordinates (P Q : (twist a b).Point) :
    sym2 (coordinates a b P) (coordinates a b Q) =
      ![P.sym2x Q 0, c a b * P.sym2x Q 1, c a b ^ 2 * P.sym2x Q 2] := by
  ext i
  fin_cases i <;> simp [sym2, coordinates, Point.sym2x] <;> ring

theorem quad_coordinates (z : Fin 3 → RatFunc k) :
    quad ((short a b).map (ι.comp C)) ![z 0, c a b * z 1, c a b ^ 2 * z 2] =
      ![quad (twist a b) z 0, c a b * quad (twist a b) z 1, c a b ^ 2 * quad (twist a b) z 2] := by
  ext i
  fin_cases i <;> simp [quad, b₂, b₄, b₆, b₈] <;> ring

variable [(short a b).IsElliptic]

theorem law : Quadratic fun A : (twist a b).Point => (height a b A : ℤ) := by
  intro P Q
  obtain ⟨t, nonzero, relation⟩ := Point.sym2x_add_sub_eq_addSubMap_sym2x P Q
  rw [eval_addSubMap] at relation
  have core := parallelogram ι (RatFunc.algebraMap_injective k) (short a b) nonzero (t := t)
    (xP := coordinates a b P) (xQ := coordinates a b Q) (xS := coordinates a b (P + Q))
    (xD := coordinates a b (P - Q)) (by
      rw [sym2_coordinates, sym2_coordinates, quad_coordinates, ← relation]
      ext i
      fin_cases i <;> simp <;> ring)
    (represents a b P) (represents a b Q) (represents a b (P + Q)) (represents a b (P - Q))
  change ((degree (rep a b (P + Q)) : ℕ) : ℤ) + (degree (rep a b (P - Q)) : ℕ) =
    2 * (degree (rep a b P) : ℕ) + 2 * (degree (rep a b Q) : ℕ)
  exact_mod_cast core

omit [(short a b).IsElliptic]

theorem height_le_of_abscissa {X Y : RatFunc k} (h : (twist a b).Nonsingular X Y) {n d : k[X]}
    (nonzero : d ≠ 0) (quotient : X / c a b = ι n / ι d) :
    height a b (.some X Y h) ≤ max n.natDegree d.natDegree := by
  have unit := c_ne_zero a b
  have denominator : ι d ≠ 0 := RatFunc.algebraMap_ne_zero nonzero
  rw [← degree_pair]
  refine height_le a b (d := ι d / c a b) (div_ne_zero denominator unit) ?_
  rw [eq_div_iff denominator] at quotient
  ext i
  fin_cases i
  · simp only [coordinates, Point.xRep_some, Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, Function.comp_apply]
    rw [← quotient]
    field_simp
  · simp only [coordinates, Point.xRep_some, Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, Function.comp_apply, mul_one]
    field_simp

theorem height_eq_of_abscissa {X Y : RatFunc k} (h : (twist a b).Nonsingular X Y) {n d : k[X]}
    (coprime : IsCoprime n d) (nonzero : d ≠ 0) (quotient : X / c a b = ι n / ι d) :
    height a b (.some X Y h) = max n.natDegree d.natDegree := by
  have unit := c_ne_zero a b
  have denominator : ι d ≠ 0 := RatFunc.algebraMap_ne_zero nonzero
  rw [← degree_pair]
  refine height_eq a b ⟨primitive_of_coprime coprime, ι d / c a b, div_ne_zero denominator unit, ?_⟩
  rw [eq_div_iff denominator] at quotient
  ext i
  fin_cases i
  · simp only [coordinates, Point.xRep_some, Fin.zero_eta, Pi.smul_apply, Matrix.cons_val_zero,
      smul_eq_mul, Function.comp_apply]
    rw [← quotient]
    field_simp
  · simp only [coordinates, Point.xRep_some, Fin.mk_one, Pi.smul_apply, Matrix.cons_val_one,
      Matrix.cons_val_zero, smul_eq_mul, Function.comp_apply, mul_one]
    field_simp

structure Odd (ξ η : RatFunc k) : Prop where
  equation : c a b * η ^ 2 = ξ ^ 3 + ι (C a) * ξ + ι (C b)
  unit : η ≠ 0

structure Endo (σ : RatFunc k →+* RatFunc k) (u : RatFunc k) : Prop where
  unit : u ≠ 0
  first : σ (ι (C a)) = ι (C a)
  second : σ (ι (C b)) = ι (C b)
  cubic : σ (c a b) = c a b * u ^ 2

variable {a b} {σ : RatFunc k →+* RatFunc k} {u ξ η : RatFunc k}

theorem Endo.scaling (e : Endo a b σ u) :
    Scaling σ u (ι (C a) * c a b ^ 2) (ι (C b) * c a b ^ 3) (ι (C a) * c a b ^ 2) (ι (C b) * c a b ^ 3) where
  unit := e.unit
  first := by rw [map_mul, map_pow, e.first, e.cubic]; ring
  second := by rw [map_mul, map_pow, e.second, e.cubic]; ring

noncomputable def Endo.map (e : Endo a b σ u) : (twist a b).Point →+ (twist a b).Point :=
  e.scaling.map

theorem Endo.map_some (e : Endo a b σ u) {X Y : RatFunc k} (h : (twist a b).Nonsingular X Y) :
    e.map (.some X Y h) = .some (σ X / u ^ 2) (σ Y / u ^ 3) (e.scaling.nonsingular h) :=
  rfl

theorem Endo.abscissa (e : Endo a b σ u) (X : RatFunc k) : σ X / u ^ 2 / c a b = σ (X / c a b) := by
  have unit := e.unit
  have nonzero := c_ne_zero a b
  rw [map_div₀, e.cubic]
  field_simp

theorem Endo.odd (e : Endo a b σ u) (o : Odd a b ξ η) : Odd a b (σ ξ) (σ η * u) where
  equation := by
    have image := congrArg σ o.equation
    simp only [map_mul, map_pow, map_add, e.first, e.second, e.cubic] at image
    linear_combination image
  unit := mul_ne_zero (fun zero => o.unit (σ.injective (by rw [zero, map_zero]))) e.unit

section Points

variable [NeZero (2 : RatFunc k)]

theorem Odd.nonsingular (o : Odd a b ξ η) : (twist a b).Nonsingular (c a b * ξ) (c a b ^ 2 * η) := by
  rw [nonsingular_short]
  refine ⟨?_, Or.inr (mul_ne_zero two_ne_zero (mul_ne_zero (pow_ne_zero 2 (c_ne_zero a b)) o.unit))⟩
  linear_combination c a b ^ 3 * o.equation

noncomputable def Odd.point (o : Odd a b ξ η) : (twist a b).Point :=
  .some _ _ o.nonsingular

theorem Odd.point_eq {ξ' η' : RatFunc k} (o : Odd a b ξ η) (o' : Odd a b ξ' η') (first : ξ = ξ')
    (second : η = η') : o.point = o'.point := by
  subst first second
  rfl

theorem Odd.height (o : Odd a b ξ η) : height a b o.point = max ξ.num.natDegree ξ.denom.natDegree := by
  rw [Odd.point, height_some, mul_div_cancel_left₀ _ (c_ne_zero a b)]

theorem Endo.map_point (e : Endo a b σ u) (o : Odd a b ξ η) : e.map o.point = (e.odd o).point := by
  have unit := e.unit
  rw [Odd.point, e.map_some, Odd.point]
  simp only [Point.some.injEq, map_mul, map_pow, e.cubic]
  constructor <;> field_simp

end Points

section Substitution

open IntermediateField

theorem degree_comp (τ : RatFunc k →ₐ[k] RatFunc k) (f : RatFunc k) :
    max (τ f).num.natDegree (τ f).denom.natDegree =
      max f.num.natDegree f.denom.natDegree *
        max (τ RatFunc.X).num.natDegree (τ RatFunc.X).denom.natDegree := by
  rw [← RatFunc.finrank_eq_max_natDegree, ← RatFunc.finrank_eq_max_natDegree,
    ← RatFunc.finrank_eq_max_natDegree]
  have upper : (⊤ : IntermediateField k (RatFunc k)).map τ = k⟮τ RatFunc.X⟯ := by
    rw [← RatFunc.adjoin_X, IntermediateField.adjoin_map, Set.image_singleton]
  have lower : (k⟮f⟯).map τ = k⟮τ f⟯ := by
    rw [IntermediateField.adjoin_map, Set.image_singleton]
  have below : k⟮τ f⟯ ≤ k⟮τ RatFunc.X⟯ := by
    rw [← lower, ← upper]
    exact IntermediateField.map_mono _ le_top
  have relative : relfinrank k⟮τ f⟯ k⟮τ RatFunc.X⟯ = Module.finrank k⟮f⟯ (RatFunc k) := by
    rw [← lower, ← upper, relfinrank_map_map, relfinrank_top_right]
  rw [← relfinrank_mul_finrank_top below, relative]

theorem exists_substitution {ξ : RatFunc k} (nonconstant : ¬∃ r, ξ = RatFunc.C r) :
    ∃ τ : RatFunc k →ₐ[k] RatFunc k, τ RatFunc.X = ξ := by
  have injective : Function.Injective (aeval (R := k) ξ) :=
    transcendental_iff_injective.mp (RatFunc.transcendental_of_ne_C ξ nonconstant)
  refine ⟨RatFunc.liftAlgHom (aeval ξ) (nonZeroDivisors_le_comap_nonZeroDivisors_of_injective _ injective), ?_⟩
  rw [RatFunc.liftAlgHom_apply, RatFunc.num_X, RatFunc.denom_X, aeval_X, map_one, div_one]

theorem constant (r : k) : ι (C r) = algebraMap k (RatFunc k) r :=
  (IsScalarTower.algebraMap_apply k k[X] (RatFunc k) r).symm

theorem c_eq : c a b = RatFunc.X ^ 3 + ι (C a) * RatFunc.X + ι (C b) := by
  simp [c, cubic, RatFunc.algebraMap_X]

theorem Odd.endo (o : Odd a b ξ η) (τ : RatFunc k →ₐ[k] RatFunc k) (image : τ RatFunc.X = ξ) :
    Endo a b τ.toRingHom η where
  unit := o.unit
  first := by rw [constant]; exact τ.commutes a
  second := by rw [constant]; exact τ.commutes b
  cubic := by
    rw [o.equation, c_eq]
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_add, map_mul, map_pow, image, constant,
      AlgHom.commutes]

theorem Endo.height_algebra {τ : RatFunc k →ₐ[k] RatFunc k} (e : Endo a b τ.toRingHom u)
    (A : (twist a b).Point) :
    height a b (e.map A) =
      height a b A * max (τ RatFunc.X).num.natDegree (τ RatFunc.X).denom.natDegree := by
  rcases A with _ | ⟨X, Y, h⟩
  · rw [← Point.zero_def, map_zero, height_zero, zero_mul]
  · rw [e.map_some, height_some, e.abscissa, height_some]
    exact degree_comp τ _

end Substitution

section Frobenius

variable (p : ℕ) [Fact p.Prime] [CharP k p]

theorem frobenius_endo {m : ℕ} (half : p = 2 * m + 1) (first : a ^ p = a) (second : b ^ p = b) :
    Endo a b (frobenius (RatFunc k) p) (c a b ^ m) where
  unit := pow_ne_zero m (c_ne_zero a b)
  first := by rw [frobenius_def, ← map_pow, ← C_pow, first]
  second := by rw [frobenius_def, ← map_pow, ← C_pow, second]
  cubic := by rw [frobenius_def, half]; ring

theorem Endo.height_frobenius (e : Endo a b (frobenius (RatFunc k) p) u) (A : (twist a b).Point) :
    height a b (e.map A) = p * height a b A := by
  rcases A with _ | ⟨X, Y, h⟩
  · rw [← Point.zero_def, map_zero, height_zero, mul_zero]
  · have quotient : frobenius (RatFunc k) p X / u ^ 2 / c a b =
        ι ((X / c a b).num ^ p) / ι ((X / c a b).denom ^ p) := by
      rw [e.abscissa, frobenius_def, map_pow, map_pow, ← div_pow, RatFunc.num_div_denom]
    rw [e.map_some, height_eq_of_abscissa a b _ ((RatFunc.isCoprime_num_denom _).pow)
      (pow_ne_zero p (RatFunc.denom_ne_zero _)) quotient, natDegree_pow, natDegree_pow, height_some,
      Nat.mul_max_mul_left]

end Frobenius

section Sums

variable [NeZero (2 : RatFunc k)] {ξ₁ η₁ ξ₂ η₂ : RatFunc k}

omit [NeZero (2 : RatFunc k)] in
theorem Odd.neg (o : Odd a b ξ η) : Odd a b ξ (-η) :=
  ⟨by rw [neg_sq]; exact o.equation, neg_ne_zero.mpr o.unit⟩

theorem Odd.neg_point (o : Odd a b ξ η) : -o.point = o.neg.point := by
  rw [Odd.point, Point.neg_some, Odd.point]
  simp only [negY_short, mul_neg]

theorem Odd.abscissa_add (o₁ : Odd a b ξ₁ η₁) (o₂ : Odd a b ξ₂ η₂) (distinct : ξ₁ ≠ ξ₂) :
    ∃ X Y, ∃ h : (twist a b).Nonsingular X Y, o₁.point + o₂.point = .some X Y h ∧
      X / c a b = c a b * (η₁ - η₂) ^ 2 / (ξ₁ - ξ₂) ^ 2 - ξ₁ - ξ₂ := by
  have nonzero := c_ne_zero a b
  have difference : ξ₁ - ξ₂ ≠ 0 := sub_ne_zero.mpr distinct
  have hx : c a b * ξ₁ ≠ c a b * ξ₂ := fun equal => distinct (mul_left_cancel₀ nonzero equal)
  refine ⟨_, _, _, Point.add_of_X_ne hx, ?_⟩
  rw [slope_of_X_ne hx]
  simp only [addX, short_a₁, short_a₂]
  field_simp
  ring

end Sums

section Torsion

theorem two_torsion_of_height_zero {A : (twist a b).Point} (zero : height a b A = 0) : 2 • A = 0 := by
  rcases A with _ | ⟨X, Y, h⟩
  · rfl
  · have nonzero := c_ne_zero a b
    rw [height_some] at zero
    have numerator : (X / c a b).num.natDegree = 0 := by lia
    have denominator : (X / c a b).denom.natDegree = 0 := by lia
    have quotient := RatFunc.num_div_denom (X / c a b)
    rw [eq_C_of_natDegree_eq_zero numerator, eq_C_of_natDegree_eq_zero denominator, constant, constant,
      ← map_div₀] at quotient
    set r := (X / c a b).num.coeff 0 / (X / c a b).denom.coeff 0 with hr
    have abscissa : X = c a b * algebraMap k (RatFunc k) r := by
      rw [quotient]
      field_simp
    have equation := ((nonsingular_short _ _ _ _).mp h).1
    have value : Y * Y = c a b * c a b * c a b * algebraMap k (RatFunc k) (r ^ 3 + a * r + b) := by
      rw [abscissa, constant, constant] at equation
      simp only [map_add, map_mul, map_pow]
      linear_combination equation
    have vanish : Y = 0 := by
      by_contra unit
      have scalar : algebraMap k (RatFunc k) (r ^ 3 + a * r + b) ≠ 0 := by
        intro scalar
        rw [scalar, mul_zero] at value
        exact unit (mul_self_eq_zero.mp value)
      have three : (c a b).intDegree = 3 := by
        rw [c, RatFunc.intDegree_polynomial, natDegree_cubic]
        rfl
      have degrees := congrArg RatFunc.intDegree value
      rw [RatFunc.intDegree_mul unit unit, RatFunc.intDegree_mul (mul_ne_zero (mul_ne_zero nonzero nonzero) nonzero) scalar,
        RatFunc.intDegree_mul (mul_ne_zero nonzero nonzero) nonzero, RatFunc.intDegree_mul nonzero nonzero, three,
        RatFunc.algebraMap_eq_C, RatFunc.intDegree_C] at degrees
      lia
    subst vanish
    rw [two_nsmul]
    exact Point.add_of_Y_eq rfl (by rw [negY_short, neg_zero])

theorem exists_odd_of_height_pos [NeZero (2 : RatFunc k)] {A : (twist a b).Point}
    (positive : 0 < height a b A) :
    ∃ ξ η, ∃ o : Odd a b ξ η, A = o.point ∧ ¬∃ r, ξ = RatFunc.C r := by
  rcases A with _ | ⟨X, Y, h⟩
  · rw [← Point.zero_def, height_zero] at positive
    exact absurd positive (lt_irrefl 0)
  · have nonzero := c_ne_zero a b
    have equation := ((nonsingular_short _ _ _ _).mp h).1
    have ordinate : Y ≠ 0 := by
      rintro rfl
      have root : X / c a b ^ 1 * (X ^ 3 + ι (C a) * c a b ^ 2 * X + ι (C b) * c a b ^ 3) = 0 := by
        rw [← equation]
        ring
      have algebraic : (aeval (X / c a b)) (cubic a b) = 0 := by
        have : aeval (X / c a b) (cubic a b) * c a b ^ 3 =
            X ^ 3 + ι (C a) * c a b ^ 2 * X + ι (C b) * c a b ^ 3 := by
          simp only [cubic, map_add, map_mul, map_pow, aeval_X, aeval_C, constant]
          field_simp
        have zero : aeval (X / c a b) (cubic a b) * c a b ^ 3 = 0 := by
          rw [this, ← equation]
          ring
        exact (mul_eq_zero.mp zero).resolve_right (pow_ne_zero 3 nonzero)
      have constant' : ∃ r, X / c a b = RatFunc.C r := by
        by_contra nonconstant
        exact RatFunc.transcendental_of_ne_C _ nonconstant ⟨cubic a b, (cubic_monic a b).ne_zero, algebraic⟩
      obtain ⟨r, value⟩ := constant'
      rw [height_some, value, RatFunc.num_C, RatFunc.denom_C, natDegree_C, natDegree_one] at positive
      exact absurd positive (by simp)
    refine ⟨X / c a b, Y / c a b ^ 2, ⟨?_, div_ne_zero ordinate (pow_ne_zero 2 nonzero)⟩, ?_, ?_⟩
    · field_simp
      linear_combination equation
    · simp only [Odd.point, Point.some.injEq]
      constructor <;> field_simp
    · rintro ⟨r, value⟩
      rw [height_some, value, RatFunc.num_C, RatFunc.denom_C, natDegree_C, natDegree_one] at positive
      exact absurd positive (by simp)

end Torsion

end Generic

section Finite

variable {p : ℕ} [Fact p.Prime] (a b : ZMod p) (m : ℕ)

noncomputable def weight (s x : ZMod p) : ℕ :=
  if (cubic a b).eval x = 0 then 1 else if (cubic a b).eval x ^ m = s then 2 else 0

noncomputable def divisor (s : ZMod p) : (ZMod p)[X] :=
  ∏ x : ZMod p, (X - C x) ^ weight a b m s x

noncomputable def numerator (s : ZMod p) : (ZMod p)[X] :=
  cubic a b * (cubic a b ^ m - C s) ^ 2 - (X ^ p - X) ^ 2 * (X ^ p + X)

theorem product : (X ^ p - X : (ZMod p)[X]) = ∏ x : ZMod p, (X - C x) := by
  have one : 1 < p := (Fact.out : p.Prime).one_lt
  have roots : (X ^ p - X : (ZMod p)[X]).roots = Finset.univ.val := by
    have := FiniteField.roots_X_pow_card_sub_X (ZMod p)
    rwa [ZMod.card] at this
  have degree : (X ^ p - X : (ZMod p)[X]).natDegree = p := natDegree_X_pow_sub_X one
  have monic : (X ^ p - X : (ZMod p)[X]).Monic :=
    monic_X_pow_sub (by rw [degree_X]; exact_mod_cast one)
  have split := prod_multiset_X_sub_C_of_monic_of_roots_card_eq monic (by rw [roots, degree]; simp)
  rw [roots] at split
  exact split.symm

theorem weight_le (s x : ZMod p) : weight a b m s x ≤ 2 := by
  unfold weight
  split_ifs <;> lia

theorem divisor_monic (s : ZMod p) : (divisor a b m s).Monic :=
  monic_prod_of_monic _ _ fun x _ => (monic_X_sub_C x).pow _

theorem natDegree_divisor (s : ZMod p) : (divisor a b m s).natDegree = ∑ x : ZMod p, weight a b m s x := by
  rw [divisor, natDegree_prod_of_monic _ _ fun x _ => (monic_X_sub_C x).pow _]
  simp

theorem divisor_dvd_denominator (s : ZMod p) : divisor a b m s ∣ (X ^ p - X) ^ 2 := by
  rw [product, ← Finset.prod_pow]
  exact Finset.prod_dvd_prod_of_dvd _ _ fun x _ => pow_dvd_pow _ (weight_le a b m s x)

theorem divisor_dvd_square (s : ZMod p) : divisor a b m s ∣ cubic a b * (cubic a b ^ m - C s) ^ 2 := by
  refine Finset.prod_dvd_of_coprime ?_ ?_
  · intro x _ y _ distinct
    exact (isCoprime_X_sub_C_of_isUnit_sub (sub_ne_zero.mpr distinct).isUnit).pow
  · intro x _
    unfold weight
    split_ifs with root residue
    · rw [pow_one]
      exact dvd_mul_of_dvd_left (dvd_iff_isRoot.mpr root) _
    · refine dvd_mul_of_dvd_right (pow_dvd_pow_of_dvd (dvd_iff_isRoot.mpr ?_) 2) _
      simp [IsRoot, residue]
    · rw [pow_zero]
      exact one_dvd _

theorem divisor_dvd_numerator (s : ZMod p) : divisor a b m s ∣ numerator a b m s :=
  dvd_sub (divisor_dvd_square a b m s) (dvd_mul_of_dvd_left (divisor_dvd_denominator a b m s) _)

theorem cubic_pow : cubic a b ^ p = X ^ (3 * p) + C a * X ^ p + C b := by
  unfold cubic
  rw [add_pow_char, add_pow_char, mul_pow, ← C_pow, ← C_pow, ZMod.pow_card, ZMod.pow_card, ← pow_mul]

variable {m}

theorem natDegree_numerator (half : p = 2 * m + 1) (s : ZMod p) :
    (numerator a b m s).natDegree ≤ 2 * p + 1 := by
  have frobenius := cubic_pow a b
  have expand : numerator a b m s = C a * X ^ p + C b + X ^ (2 * p + 1) + X ^ (p + 2) - X ^ 3 -
      2 * C s * cubic a b ^ (m + 1) + C s ^ 2 * cubic a b := by
    unfold numerator
    subst half
    linear_combination frobenius
  have power : (cubic a b ^ (m + 1)).natDegree ≤ 2 * p + 1 := by
    refine (natDegree_pow_le).trans ?_
    rw [natDegree_cubic]
    lia
  have single : (cubic a b).natDegree ≤ 2 * p + 1 := by
    rw [natDegree_cubic]
    lia
  rw [expand]
  refine natDegree_add_le_of_degree_le (natDegree_sub_le_of_le ?_ ?_ |>.trans (max_self _).le) ?_
  · refine natDegree_sub_le_of_le ?_ ?_ |>.trans (max_self _).le
    · compute_degree
      lia
    · compute_degree
      lia
  · rw [mul_assoc, ← C_ofNat]
    exact (natDegree_C_mul_le _ _).trans ((natDegree_C_mul_le _ _).trans power)
  · rw [← C_pow]
    exact (natDegree_C_mul_le _ _).trans single

theorem weight_add (half : p = 2 * m + 1) (x : ZMod p) : weight a b m 1 x + weight a b m (-1) x = 2 := by
  have distinct : (1 : ZMod p) ≠ -1 := by
    intro equal
    have zero : ((2 : ℕ) : ZMod p) = 0 := by
      push_cast
      linear_combination equal
    have divides := (ZMod.natCast_eq_zero_iff 2 p).mp zero
    have := Nat.le_of_dvd (by lia) divides
    have := (Fact.out : p.Prime).two_le
    lia
  unfold weight
  by_cases root : (cubic a b).eval x = 0
  · simp [root]
  · have halves : p / 2 = m := by lia
    rcases ZMod.pow_div_two_eq_neg_one_or_one p root with one | minus
    · rw [halves] at one
      simp [root, one, distinct]
    · rw [halves] at minus
      simp [root, minus, distinct.symm]

theorem weight_sum (half : p = 2 * m + 1) :
    ∑ x : ZMod p, weight a b m 1 x + ∑ x : ZMod p, weight a b m (-1) x = 2 * p := by
  rw [← Finset.sum_add_distrib, Finset.sum_congr rfl fun x _ => weight_add a b half x]
  simp [mul_comm]

theorem neZero_two (half : p = 2 * m + 1) : NeZero (2 : RatFunc (ZMod p)) := by
  refine ⟨fun zero => ?_⟩
  have cast : ((2 : ℕ) : RatFunc (ZMod p)) = 0 := by exact_mod_cast zero
  have divides := (CharP.cast_eq_zero_iff (RatFunc (ZMod p)) p 2).mp cast
  have := Nat.le_of_dvd (by lia) divides
  have := (Fact.out : p.Prime).two_le
  lia

theorem sign_odd {s : ZMod p} (sign : s ^ 2 = 1) : Odd a b RatFunc.X (ι (C s)) where
  equation := by rw [← map_pow, ← C_pow, sign, C_1, map_one, mul_one, c_eq]
  unit := by
    refine RatFunc.algebraMap_ne_zero (C_ne_zero.mpr ?_)
    rintro rfl
    rw [zero_pow two_ne_zero] at sign
    exact zero_ne_one sign

theorem frobenius_odd (half : p = 2 * m + 1) : Odd a b (RatFunc.X ^ p : RatFunc (ZMod p)) (c a b ^ m) := by
  have image := (frobenius_endo (a := a) (b := b) p half (ZMod.pow_card a) (ZMod.pow_card b)).odd
    (sign_odd a b (one_pow 2))
  simpa [frobenius_def] using image

theorem height_sum_le [NeZero (2 : RatFunc (ZMod p))] (half : p = 2 * m + 1) {s : ZMod p} (sign : s ^ 2 = 1) :
    height a b ((frobenius_odd a b half).point + (sign_odd a b sign).point) +
      ∑ x : ZMod p, weight a b m s x ≤ 2 * p + 1 := by
  have one : 1 < p := (Fact.out : p.Prime).one_lt
  have base : (X ^ p - X : (ZMod p)[X]) ≠ 0 := by
    intro zero
    have degree := natDegree_X_pow_sub_X (R := ZMod p) one
    rw [zero, natDegree_zero] at degree
    lia
  have distinct : (RatFunc.X ^ p : RatFunc (ZMod p)) ≠ RatFunc.X := by
    intro equal
    refine base (RatFunc.algebraMap_injective (ZMod p) ?_)
    rw [map_sub, map_pow, RatFunc.algebraMap_X, equal, sub_self, map_zero]
  have difference : (RatFunc.X ^ p - RatFunc.X : RatFunc (ZMod p)) ≠ 0 := sub_ne_zero.mpr distinct
  obtain ⟨X₃, Y₃, h, sum, quotient⟩ := (frobenius_odd a b half).abscissa_add (sign_odd a b sign) distinct
  obtain ⟨n, hn⟩ := divisor_dvd_numerator a b m s
  obtain ⟨d, hd⟩ := divisor_dvd_denominator a b m s
  have monic := divisor_monic a b m s
  have nonzero : d ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hd
    exact base (pow_eq_zero_iff two_ne_zero |>.mp hd)
  have top : ι (divisor a b m s) * ι n = c a b * (c a b ^ m - ι (C s)) ^ 2 -
      (RatFunc.X ^ p - RatFunc.X) ^ 2 * (RatFunc.X ^ p + RatFunc.X) := by
    rw [← map_mul, ← hn]
    simp [numerator, c, RatFunc.algebraMap_X]
  have bottom : ι (divisor a b m s) * ι d = (RatFunc.X ^ p - RatFunc.X) ^ 2 := by
    rw [← map_mul, ← hd]
    simp [RatFunc.algebraMap_X]
  have unit : ι (divisor a b m s) ≠ 0 := RatFunc.algebraMap_ne_zero monic.ne_zero
  have denominator : ι d ≠ 0 := RatFunc.algebraMap_ne_zero nonzero
  have reduced : X₃ / c a b = ι n / ι d := by
    rw [quotient, eq_div_iff denominator]
    refine mul_left_cancel₀ unit ?_
    rw [top, mul_left_comm, bottom]
    field_simp
    ring
  have bound := height_le_of_abscissa a b h nonzero reduced
  have degree := natDegree_numerator a b half s
  have first : n.natDegree + (divisor a b m s).natDegree ≤ 2 * p + 1 := by
    by_cases zero : n = 0
    · rw [zero, natDegree_zero, zero_add]
      have := congrArg natDegree hd
      rw [natDegree_pow, natDegree_X_pow_sub_X one, natDegree_mul monic.ne_zero nonzero] at this
      lia
    · rw [hn, natDegree_mul monic.ne_zero zero] at degree
      lia
  have second : d.natDegree + (divisor a b m s).natDegree = 2 * p := by
    have := congrArg natDegree hd
    rw [natDegree_pow, natDegree_X_pow_sub_X one, natDegree_mul monic.ne_zero nonzero] at this
    lia
  rw [sum, ← natDegree_divisor]
  rcases max_cases n.natDegree d.natDegree with ⟨equal, -⟩ | ⟨equal, -⟩ <;> rw [equal] at bound <;> lia

theorem generic_relation [NeZero (2 : RatFunc (ZMod p))] [(short a b).IsElliptic] (half : p = 2 * m + 1) :
    2 • ((frobenius_endo (a := a) (b := b) p half (ZMod.pow_card a) (ZMod.pow_card b)).map
          ((frobenius_endo (a := a) (b := b) p half (ZMod.pow_card a) (ZMod.pow_card b)).map
            (sign_odd a b (one_pow 2)).point) -
        ((p : ℤ) + 1 - (1 + ∑ x : ZMod p, weight a b m 1 x : ℕ)) •
          (frobenius_endo (a := a) (b := b) p half (ZMod.pow_card a) (ZMod.pow_card b)).map
            (sign_odd a b (one_pow 2)).point +
        (p : ℤ) • (sign_odd a b (one_pow 2)).point) = 0 := by
  have prime : 2 ≤ p := (Fact.out : p.Prime).two_le
  set e := frobenius_endo (a := a) (b := b) p half (ZMod.pow_card a) (ZMod.pow_card b) with he
  set oP := sign_odd a b (one_pow 2 : (1 : ZMod p) ^ 2 = 1) with hoP
  set P := oP.point with hP
  set oQ := frobenius_odd a b half with hoQ
  set H : (twist a b).Point → ℤ := fun A => (height a b A : ℤ) with hH
  have L : Quadratic H := law a b
  have image : e.map P = oQ.point := by
    rw [hP, e.map_point]
    exact Odd.point_eq _ _ (by rw [frobenius_def]) (by rw [frobenius_def, C_1, map_one, one_pow, one_mul])
  have frobenius : ∀ A, H (e.map A) = p * H A := by
    intro A
    simp only [hH, e.height_frobenius p A, Nat.cast_mul]
  have HP : H P = 1 := by
    simp only [hH, hP, oP.height, RatFunc.num_X, RatFunc.denom_X, natDegree_X, natDegree_one]
    rfl
  have HQ : H (e.map P) = p := by rw [frobenius, HP, mul_one]
  have HQ₂ : H (e.map (e.map P)) = p * p := by rw [frobenius, HQ]
  have negative : -P = (sign_odd a b (show (-1 : ZMod p) ^ 2 = 1 by ring)).point := by
    rw [hP, oP.neg_point]
    exact Odd.point_eq _ _ rfl (by rw [C_neg, map_neg])
  have plus : height a b (e.map P + P) + ∑ x : ZMod p, weight a b m 1 x ≤ 2 * p + 1 := by
    rw [image]
    exact height_sum_le a b half (one_pow 2 : (1 : ZMod p) ^ 2 = 1)
  have minus : height a b (e.map P - P) + ∑ x : ZMod p, weight a b m (-1) x ≤ 2 * p + 1 := by
    rw [sub_eq_add_neg, negative, image]
    exact height_sum_le a b half (show (-1 : ZMod p) ^ 2 = 1 by ring)
  have weights := weight_sum a b half
  zify at plus minus weights
  have parallel := L (e.map P) P
  rw [HQ, HP] at parallel
  simp only [hH] at parallel
  have Hminus : H (e.map P - P) = (1 + ∑ x : ZMod p, weight a b m 1 x : ℕ) := by
    simp only [hH]
    push_cast
    lia
  have Hplus : H (e.map P + P) = 2 * p + 2 - (1 + ∑ x : ZMod p, weight a b m 1 x : ℕ) := by
    simp only [hH]
    push_cast
    lia
  set N : ℤ := ((1 + ∑ x : ZMod p, weight a b m 1 x : ℕ) : ℤ) with hN
  have pair : pairing H (e.map P) P = (p : ℤ) + 1 - N := by
    simp only [pairing, Hplus, HQ, HP]
    ring
  have positive : 0 < height a b (e.map P + P) := by
    by_contra vanish
    have zero : H (e.map P + P) = 0 := by
      simp only [hH]
      lia
    have double := Heights.add H (e.map P) ((2 : ℤ) • P)
    rw [L.zsmul, L.pairing_zsmul_right, HQ, HP, pair] at double
    have nonnegative : 0 ≤ H (e.map P + (2 : ℤ) • P) := by
      simp only [hH]
      exact Int.natCast_nonneg _
    lia
  obtain ⟨ξ, η, oR, sum, nonconstant⟩ := exists_odd_of_height_pos positive
  obtain ⟨τ, hτ⟩ := exists_substitution nonconstant
  have ε := oR.endo τ hτ
  have εP : ε.map P = e.map P + P := by
    rw [sum, hP, ε.map_point]
    refine Odd.point_eq _ _ hτ ?_
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe]
    rw [C_1, map_one, map_one, one_mul]
  have εQ : ε.map (e.map P) = e.map (e.map P + P) := by
    rw [sum, image, ε.map_point, e.map_point]
    refine Odd.point_eq _ _ ?_ ?_
    · simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, hτ, frobenius_def]
    · have cubic := ε.cubic
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at cubic
      simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe, map_pow, cubic, frobenius_def]
      have power : η ^ p = η ^ (2 * m + 1) := by rw [← half]
      rw [power]
      ring
  have difference : ε.map (e.map P - P) = e.map (e.map P) - P := by
    rw [map_sub, εQ, εP, map_add]
    abel
  have Hdifference : H (e.map (e.map P) - P) = N * (2 * p + 2 - N) := by
    rw [← difference, ← Hplus, ← Hminus]
    simp only [hH, ε.height_algebra, hτ, sum, oR.height, Nat.cast_mul]
  have pair₂ : pairing H (e.map (e.map P)) P = (p : ℤ) * p + 1 - N * (2 * p + 2 - N) := by
    have opposite := L.pairing_zsmul_right (-1) (e.map (e.map P)) P
    rw [neg_one_zsmul] at opposite
    simp only [pairing, ← sub_eq_add_neg, Hdifference, HQ₂, L.neg, HP] at opposite
    simp only [pairing, HQ₂, HP]
    linear_combination opposite
  have pair₁ : pairing H (e.map (e.map P)) (e.map P) = p * ((p : ℤ) + 1 - N) := by
    rw [← pair]
    simp only [pairing, ← map_add, frobenius]
    ring
  have total := L.combination (e.map (e.map P)) (e.map P) P (-((p : ℤ) + 1 - N)) p
  rw [HQ₂, HQ, HP, pair₁, pair₂, pair] at total
  have vanish : height a b (e.map (e.map P) - ((p : ℤ) + 1 - N) • e.map P + (p : ℤ) • P) = 0 := by
    have : H (e.map (e.map P) + -((p : ℤ) + 1 - N) • e.map P + (p : ℤ) • P) = 0 := by
      rw [total]
      ring
    rw [neg_smul, ← sub_eq_add_neg] at this
    simp only [hH] at this
    exact_mod_cast this
  exact two_torsion_of_height_zero vanish

end Finite

end Vjl.Characteristic
