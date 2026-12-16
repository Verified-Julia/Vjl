/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.AlgebraicGeometry.EllipticCurve.Affine.AddSubMap
import Mathlib.RingTheory.Ideal.Quotient.Basic
import Mathlib.RingTheory.Ideal.Maximal

namespace Vjl.Heights

open Polynomial

section Vectors

variable {k : Type*} [Field k] {n : ℕ}

def Primitive (v : Fin n → k[X]) : Prop :=
  Ideal.span (Set.range v) = ⊤

def degree (v : Fin n → k[X]) : ℕ :=
  Finset.univ.sup fun i => (v i).natDegree

def top (v : Fin n → k[X]) (d : ℕ) : Fin n → k :=
  fun i => (v i).coeff d

theorem natDegree_le_degree (v : Fin n → k[X]) (i : Fin n) : (v i).natDegree ≤ degree v :=
  Finset.le_sup (f := fun i => (v i).natDegree) (Finset.mem_univ i)

theorem Primitive.combination {v : Fin n → k[X]} (primitive : Primitive v) :
    ∃ r : Fin n → k[X], ∑ i, r i * v i = 1 :=
  Ideal.mem_span_range_iff_exists_fun.mp (primitive ▸ Submodule.mem_top)

theorem Primitive.exists_ne_zero {v : Fin n → k[X]} (primitive : Primitive v) : ∃ i, v i ≠ 0 := by
  by_contra none
  push Not at none
  obtain ⟨r, combination⟩ := primitive.combination
  simp [none] at combination

theorem degree_eq_of_cross {v w : Fin n → k[X]} (pv : Primitive v) (pw : Primitive w)
    (cross : ∀ i j, v i * w j = v j * w i) : degree v = degree w := by
  obtain ⟨r, first⟩ := pv.combination
  obtain ⟨s, second⟩ := pw.combination
  have forward : ∀ j, w j = v j * ∑ i, r i * w i := by
    intro j
    calc w j = (∑ i, r i * v i) * w j := by rw [first, one_mul]
      _ = ∑ i, r i * (v i * w j) := by rw [Finset.sum_mul]; simp only [mul_assoc]
      _ = ∑ i, r i * (v j * w i) := by simp only [cross _ j]
      _ = v j * ∑ i, r i * w i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have backward : ∀ j, v j = w j * ∑ i, s i * v i := by
    intro j
    calc v j = (∑ i, s i * w i) * v j := by rw [second, one_mul]
      _ = ∑ i, s i * (w i * v j) := by rw [Finset.sum_mul]; simp only [mul_assoc]
      _ = ∑ i, s i * (w j * v i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [mul_comm (w i), cross j i, mul_comm (v i)]
      _ = w j * ∑ i, s i * v i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  obtain ⟨j, nonzero⟩ := pw.exists_ne_zero
  have unit : (∑ i, s i * v i) * ∑ i, r i * w i = 1 := by
    have both := forward j
    rw [backward j, mul_assoc] at both
    exact (mul_left_cancel₀ nonzero (by rw [mul_one]; exact both)).symm
  have constant : (∑ i, r i * w i).natDegree = 0 :=
    natDegree_eq_zero_of_isUnit (IsUnit.of_mul_eq_one _ (by rw [mul_comm]; exact unit))
  have nonzero' : ∑ i, r i * w i ≠ 0 := by
    intro zero
    rw [zero, mul_zero] at unit
    exact zero_ne_one unit
  refine Finset.sup_congr rfl fun j _ => ?_
  by_cases zero : v j = 0
  · rw [forward j, zero, zero_mul]
  · rw [forward j, natDegree_mul zero nonzero', constant, add_zero]

theorem degree_le_of_cross {v w : Fin n → k[X]} (pv : Primitive v) (nonzero : w ≠ 0)
    (cross : ∀ i j, v i * w j = v j * w i) : degree v ≤ degree w := by
  obtain ⟨r, first⟩ := pv.combination
  have forward : ∀ j, w j = v j * ∑ i, r i * w i := by
    intro j
    calc w j = (∑ i, r i * v i) * w j := by rw [first, one_mul]
      _ = ∑ i, r i * (v i * w j) := by rw [Finset.sum_mul]; simp only [mul_assoc]
      _ = ∑ i, r i * (v j * w i) := by simp only [cross _ j]
      _ = v j * ∑ i, r i * w i := by rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
  have factor : ∑ i, r i * w i ≠ 0 := by
    intro zero
    exact nonzero (funext fun j => by rw [forward j, zero, mul_zero]; rfl)
  refine Finset.sup_le fun j _ => ?_
  by_cases zero : v j = 0
  · rw [zero, natDegree_zero]
    exact Nat.zero_le _
  · refine le_trans ?_ (natDegree_le_degree w j)
    rw [forward j, natDegree_mul zero factor]
    exact Nat.le_add_right _ _

theorem top_ne_zero {v : Fin n → k[X]} (primitive : Primitive v) : top v (degree v) ≠ 0 := by
  obtain ⟨j, nonzero⟩ := primitive.exists_ne_zero
  obtain ⟨i, -, attained⟩ := Finset.exists_mem_eq_sup Finset.univ ⟨j, Finset.mem_univ j⟩
    fun i => (v i).natDegree
  change degree v = (v i).natDegree at attained
  intro zero
  by_cases positive : degree v = 0
  · have value := congrFun zero j
    have small := natDegree_le_degree v j
    rw [positive, Nat.le_zero] at small
    simp only [top, positive, Pi.zero_apply] at value
    exact nonzero (by rw [eq_C_of_natDegree_eq_zero small, value, C_0])
  · have value := congrFun zero i
    simp only [top, attained, Pi.zero_apply, coeff_natDegree, leadingCoeff_eq_zero] at value
    rw [attained, value, natDegree_zero] at positive
    exact positive rfl

theorem degree_eq_of_top {v : Fin n → k[X]} {d : ℕ} (bound : ∀ i, (v i).natDegree ≤ d)
    (nonzero : top v d ≠ 0) : degree v = d := by
  refine le_antisymm (Finset.sup_le fun i _ => bound i) ?_
  by_contra small
  refine nonzero (funext fun i => ?_)
  exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (natDegree_le_degree v i) (not_le.mp small))

end Vectors

section Symmetric

variable {R : Type*} [CommRing R]

def sym2 (v w : Fin 2 → R) : Fin 3 → R :=
  ![v 0 * w 0, v 0 * w 1 + v 1 * w 0, v 1 * w 1]

theorem sym2_ne_zero [IsDomain R] {v w : Fin 2 → R} (first : v ≠ 0) (second : w ≠ 0) : sym2 v w ≠ 0 := by
  intro zero
  have z₀ := congrFun zero 0
  have z₁ := congrFun zero 1
  have z₂ := congrFun zero 2
  simp only [sym2, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Pi.zero_apply,
    Matrix.head_cons, Matrix.tail_cons] at z₀ z₁ z₂
  by_cases head : v 0 = 0
  · have tail : v 1 ≠ 0 := fun tail => first (by ext i; fin_cases i <;> simp [head, tail])
    have w₁ : w 1 = 0 := (mul_eq_zero.mp z₂).resolve_left tail
    rw [head, zero_mul, zero_add] at z₁
    have w₀ : w 0 = 0 := (mul_eq_zero.mp z₁).resolve_left tail
    exact second (by ext i; fin_cases i <;> simp [w₀, w₁])
  · have w₀ : w 0 = 0 := (mul_eq_zero.mp z₀).resolve_left head
    rw [w₀, mul_zero, add_zero] at z₁
    have w₁ : w 1 = 0 := (mul_eq_zero.mp z₁).resolve_left head
    exact second (by ext i; fin_cases i <;> simp [w₀, w₁])

theorem map_sym2 {S : Type*} [CommRing S] (f : R →+* S) (v w : Fin 2 → R) :
    f ∘ sym2 v w = sym2 (f ∘ v) (f ∘ w) := by
  ext i
  fin_cases i <;> simp [sym2]

end Symmetric

section Products

variable {k : Type*} [Field k] {v w : Fin 2 → k[X]}

theorem Primitive.sym2 (first : Primitive v) (second : Primitive w) : Primitive (sym2 v w) := by
  by_contra proper
  obtain ⟨M, maximal, inside⟩ := Ideal.exists_le_maximal _ proper
  have reduce : ∀ {u : Fin 2 → k[X]}, Primitive u → Ideal.Quotient.mk M ∘ u ≠ 0 := by
    intro u primitive zero
    refine maximal.ne_top (top_le_iff.mp (primitive ▸ Ideal.span_le.mpr ?_))
    rintro _ ⟨i, rfl⟩
    exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun zero i)
  have := Ideal.Quotient.field M
  refine sym2_ne_zero (reduce first) (reduce second) ?_
  rw [← map_sym2]
  ext i
  exact Ideal.Quotient.eq_zero_iff_mem.mpr (inside (Ideal.subset_span ⟨i, rfl⟩))

theorem degree_sym2 (first : Primitive v) (second : Primitive w) :
    degree (sym2 v w) = degree v + degree w := by
  have b₀ := natDegree_le_degree v 0
  have b₁ := natDegree_le_degree v 1
  have c₀ := natDegree_le_degree w 0
  have c₁ := natDegree_le_degree w 1
  refine degree_eq_of_top ?_ ?_
  · intro i
    fin_cases i
    · exact natDegree_mul_le_of_le b₀ c₀
    · exact natDegree_add_le_of_degree_le (natDegree_mul_le_of_le b₀ c₁) (natDegree_mul_le_of_le b₁ c₀)
    · exact natDegree_mul_le_of_le b₁ c₁
  · have value : top (sym2 v w) (degree v + degree w) = sym2 (top v (degree v)) (top w (degree w)) := by
      ext i
      fin_cases i
      · exact coeff_mul_add_eq_of_natDegree_le b₀ c₀
      · change (v 0 * w 1 + v 1 * w 0).coeff _ = _
        rw [coeff_add, coeff_mul_add_eq_of_natDegree_le b₀ c₁, coeff_mul_add_eq_of_natDegree_le b₁ c₀]
        rfl
      · exact coeff_mul_add_eq_of_natDegree_le b₁ c₁
    rw [value]
    exact sym2_ne_zero (top_ne_zero first) (top_ne_zero second)

end Products

section Quadratic

open WeierstrassCurve

variable {R : Type*} [CommRing R] (W : WeierstrassCurve R)

def quad (x : Fin 3 → R) : Fin 3 → R :=
  ![1 * x 0 * x 0 - W.b₄ * x 0 * x 2 - W.b₆ * x 1 * x 2 - W.b₈ * x 2 * x 2,
    2 * x 1 * x 0 + W.b₂ * x 0 * x 2 + W.b₄ * x 1 * x 2 + W.b₆ * x 2 * x 2,
    1 * x 1 * x 1 - 4 * x 0 * x 2]

theorem eval_addSubMap (x : Fin 3 → R) : (fun j => MvPolynomial.eval x (addSubMap W j)) = quad W x := by
  ext j
  fin_cases j <;> simp [addSubMap, quad] <;> ring

theorem quad_smul (c : R) (x : Fin 3 → R) : quad W (c • x) = c ^ 2 • quad W x := by
  ext j
  fin_cases j <;> simp [quad] <;> ring

theorem map_quad {S : Type*} [CommRing S] (f : R →+* S) (x : Fin 3 → R) :
    f ∘ quad W x = quad (W.map f) (f ∘ x) := by
  have two : f 2 = 2 := map_ofNat f 2
  have four : f 4 = 4 := map_ofNat f 4
  ext j
  fin_cases j <;> simp [quad, two, four]

theorem sym2_smul (c d : R) (v w : Fin 2 → R) : sym2 (c • v) (d • w) = (c * d) • sym2 v w := by
  ext j
  fin_cases j <;> simp [sym2] <;> ring

end Quadratic

section Forms

open WeierstrassCurve

variable {k : Type*} [Field k] (W : WeierstrassCurve k) [W.IsElliptic] {z : Fin 3 → k[X]}

theorem Primitive.quad (primitive : Primitive z) : Primitive (quad (W.map C) z) := by
  have powers := Ideal.span_pow_eq_top _ primitive 4
  refine top_le_iff.mp (powers ▸ Ideal.span_le.mpr ?_)
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  have condition := addSubMapCoeff_condition (W.map C) z i
  have value := congrFun (eval_addSubMap (W.map C) z)
  simp only [value] at condition
  change z i ^ 4 ∈ _
  rw [← condition]
  exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

theorem term (c : k) {a b : k[X]} {m : ℕ} (first : a.natDegree ≤ m) (second : b.natDegree ≤ m) :
    (C c * a * b).natDegree ≤ m + m ∧ (C c * a * b).coeff (m + m) = c * a.coeff m * b.coeff m := by
  rw [mul_assoc]
  refine ⟨(natDegree_C_mul_le _ _).trans (natDegree_mul_le_of_le first second), ?_⟩
  rw [coeff_C_mul, coeff_mul_add_eq_of_natDegree_le first second, mul_assoc]

theorem degree_quad (primitive : Primitive z) : degree (quad (W.map C) z) = degree z + degree z := by
  have bound := natDegree_le_degree z
  have t := fun (c : k) (a b : Fin 3) => term c (bound a) (bound b)
  have shape : quad (W.map C) z =
      ![C 1 * z 0 * z 0 - C W.b₄ * z 0 * z 2 - C W.b₆ * z 1 * z 2 - C W.b₈ * z 2 * z 2,
        C 2 * z 1 * z 0 + C W.b₂ * z 0 * z 2 + C W.b₄ * z 1 * z 2 + C W.b₆ * z 2 * z 2,
        C 1 * z 1 * z 1 - C 4 * z 0 * z 2] := by
    have two : (C 2 : k[X]) = 2 := map_ofNat C 2
    have four : (C 4 : k[X]) = 4 := map_ofNat C 4
    ext j : 1
    fin_cases j <;> simp [Heights.quad, two, four]
  have sub : ∀ {a b : k[X]}, a.natDegree ≤ degree z + degree z → b.natDegree ≤ degree z + degree z →
      (a - b).natDegree ≤ degree z + degree z :=
    fun first second => (natDegree_sub_le_of_le first second).trans (max_self _).le
  refine degree_eq_of_top ?_ ?_
  · intro j
    rw [shape]
    fin_cases j
    · exact sub (sub (sub (t _ _ _).1 (t _ _ _).1) (t _ _ _).1) (t _ _ _).1
    · exact natDegree_add_le_of_degree_le (natDegree_add_le_of_degree_le
        (natDegree_add_le_of_degree_le (t _ _ _).1 (t _ _ _).1) (t _ _ _).1) (t _ _ _).1
    · exact sub (t _ _ _).1 (t _ _ _).1
  · have value : top (quad (W.map C) z) (degree z + degree z) = Heights.quad W (top z (degree z)) := by
      rw [shape]
      ext j
      fin_cases j
      · simp only [top, Heights.quad, Fin.zero_eta, Matrix.cons_val_zero, coeff_sub, (t _ _ _).2]
      · simp only [top, Heights.quad, Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, coeff_add,
          (t _ _ _).2]
      · simp only [top, Heights.quad, Fin.reduceFinMk, Matrix.cons_val_two, Matrix.tail_cons,
          Matrix.head_cons, coeff_sub, (t _ _ _).2]
    rw [value, ← eval_addSubMap]
    exact addSubMap_ne_zero W (top_ne_zero primitive)

end Forms

section Parallelogram

variable {k : Type*} [Field k] {L : Type*} [Field L] (ι : k[X] →+* L) {n : ℕ}

def Represents (v : Fin n → k[X]) (x : Fin n → L) : Prop :=
  Primitive v ∧ ∃ c : L, c ≠ 0 ∧ c • x = ι ∘ v

theorem Represents.degree_eq (injective : Function.Injective ι) {v w : Fin n → k[X]} {x : Fin n → L}
    (first : Represents ι v x) (second : Represents ι w x) : degree v = degree w := by
  obtain ⟨pv, c, -, hv⟩ := first
  obtain ⟨pw, d, -, hw⟩ := second
  refine degree_eq_of_cross pv pw fun i j => injective ?_
  have vi := congrFun hv i
  have vj := congrFun hv j
  have wi := congrFun hw i
  have wj := congrFun hw j
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at vi vj wi wj
  rw [map_mul, map_mul, ← vi, ← vj, ← wi, ← wj]
  ring

theorem Represents.degree_le (injective : Function.Injective ι) {v w : Fin n → k[X]} {x : Fin n → L}
    (first : Represents ι v x) {d : L} (unit : d ≠ 0) (second : d • x = ι ∘ w) : degree v ≤ degree w := by
  obtain ⟨pv, c, nonzero, hv⟩ := first
  have vanish : w = 0 → False := by
    intro zero
    obtain ⟨i, entry⟩ := pv.exists_ne_zero
    have wi := congrFun second i
    have vi := congrFun hv i
    simp only [zero, Pi.smul_apply, smul_eq_mul, Function.comp_apply, Pi.zero_apply, map_zero, mul_eq_zero,
      unit, false_or] at wi
    simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply, wi, mul_zero] at vi
    exact entry (injective (by rw [← vi, map_zero]))
  refine degree_le_of_cross pv (fun zero => vanish zero) fun i j => injective ?_
  have vi := congrFun hv i
  have vj := congrFun hv j
  have wi := congrFun second i
  have wj := congrFun second j
  simp only [Pi.smul_apply, smul_eq_mul, Function.comp_apply] at vi vj wi wj
  rw [map_mul, map_mul, ← vi, ← vj, ← wi, ← wj]
  ring

theorem parallelogram (injective : Function.Injective ι) (W : WeierstrassCurve k) [W.IsElliptic]
    {xP xQ xS xD : Fin 2 → L} {t : L} (nonzero : t ≠ 0)
    (relation : t • sym2 xS xD = quad (W.map (ι.comp C)) (sym2 xP xQ)) {vP vQ vS vD : Fin 2 → k[X]}
    (rP : Represents ι vP xP) (rQ : Represents ι vQ xQ) (rS : Represents ι vS xS)
    (rD : Represents ι vD xD) :
    degree vS + degree vD = 2 * degree vP + 2 * degree vQ := by
  obtain ⟨pP, cP, nP, hP⟩ := rP
  obtain ⟨pQ, cQ, nQ, hQ⟩ := rQ
  obtain ⟨pS, cS, nS, hS⟩ := rS
  obtain ⟨pD, cD, nD, hD⟩ := rD
  have source : ι ∘ sym2 vP vQ = (cP * cQ) • sym2 xP xQ := by
    rw [map_sym2, ← hP, ← hQ, sym2_smul]
  have target : ι ∘ sym2 vS vD = (cS * cD) • sym2 xS xD := by
    rw [map_sym2, ← hS, ← hD, sym2_smul]
  have image : ι ∘ quad (W.map C) (sym2 vP vQ) = ((cP * cQ) ^ 2 * t) • sym2 xS xD := by
    rw [map_quad, WeierstrassCurve.map_map, source, quad_smul, ← relation, smul_smul]
  have equal : degree (quad (W.map C) (sym2 vP vQ)) = degree (sym2 vS vD) :=
    Represents.degree_eq ι injective (x := sym2 xS xD)
      ⟨(pP.sym2 pQ).quad W, (cP * cQ) ^ 2 * t, mul_ne_zero (pow_ne_zero 2 (mul_ne_zero nP nQ)) nonzero,
        image.symm⟩
      ⟨pS.sym2 pD, cS * cD, mul_ne_zero nS nD, target.symm⟩
  rw [degree_quad W (pP.sym2 pQ), degree_sym2 pP pQ, degree_sym2 pS pD] at equal
  lia

end Parallelogram

section Pairing

variable {G : Type*} [AddCommGroup G] (h : G → ℤ)

def Quadratic : Prop :=
  ∀ A B, h (A + B) + h (A - B) = 2 * h A + 2 * h B

def pairing (A B : G) : ℤ :=
  h (A + B) - h A - h B

variable {h}

theorem Quadratic.zero (law : Quadratic h) : h 0 = 0 := by
  have := law 0 0
  simp only [add_zero, sub_zero] at this
  lia

theorem Quadratic.neg (law : Quadratic h) (A : G) : h (-A) = h A := by
  have := law 0 A
  rw [zero_add, zero_sub, law.zero] at this
  lia

theorem Quadratic.pairing_add_left (law : Quadratic h) (A C B : G) :
    pairing h (A + C) B = pairing h A B + pairing h C B := by
  have e₁ := law (A + B) C
  have e₂ := law A (B - C)
  have e₃ := law (A + C) B
  have e₄ := law B C
  have s₁ : A + B + C = A + C + B := by abel
  have s₂ : A + (B - C) = A + B - C := by abel
  have s₃ : A - (B - C) = A + C - B := by abel
  rw [s₁] at e₁
  rw [s₂, s₃] at e₂
  have e₅ := law (C + B) A
  have e₆ := law C (B - A)
  have e₇ := law B A
  have s₅ : C + B + A = A + C + B := by abel
  have s₆ : C + (B - A) = C + B - A := by abel
  have s₇ : C - (B - A) = A + C - B := by abel
  rw [s₅] at e₅
  rw [s₆, s₇] at e₆
  have s₈ : B + C = C + B := by abel
  have s₉ : B + A = A + B := by abel
  rw [s₈] at e₄
  rw [s₉] at e₇
  simp only [pairing]
  lia

theorem pairing_comm (A B : G) : pairing h A B = pairing h B A := by
  simp only [pairing, add_comm A B]
  lia

theorem Quadratic.pairing_add_right (law : Quadratic h) (A B C : G) :
    pairing h A (B + C) = pairing h A B + pairing h A C := by
  rw [pairing_comm, law.pairing_add_left, pairing_comm B, pairing_comm C]

def Quadratic.left (law : Quadratic h) (B : G) : G →+ ℤ where
  toFun A := pairing h A B
  map_zero' := by simp [pairing, law.zero]
  map_add' A C := law.pairing_add_left A C B

theorem Quadratic.pairing_zsmul_left (law : Quadratic h) (m : ℤ) (A B : G) :
    pairing h (m • A) B = m * pairing h A B := by
  have := (law.left B).map_zsmul m A
  simpa [Quadratic.left] using this

theorem Quadratic.pairing_zsmul_right (law : Quadratic h) (m : ℤ) (A B : G) :
    pairing h A (m • B) = m * pairing h A B := by
  rw [pairing_comm, law.pairing_zsmul_left, pairing_comm]

theorem Quadratic.pairing_self (law : Quadratic h) (A : G) : pairing h A A = 2 * h A := by
  have := law A A
  rw [sub_self, law.zero] at this
  simp only [pairing]
  lia

theorem Quadratic.zsmul (law : Quadratic h) (m : ℤ) (A : G) : h (m • A) = m ^ 2 * h A := by
  have := law.pairing_self (m • A)
  rw [law.pairing_zsmul_left, law.pairing_zsmul_right, law.pairing_self] at this
  have : m * (m * (2 * h A)) = 2 * (m ^ 2 * h A) := by ring
  lia

theorem add (h : G → ℤ) (A B : G) : h (A + B) = h A + h B + pairing h A B := by
  simp only [pairing]
  lia

theorem Quadratic.combination (law : Quadratic h) (A B C : G) (s t : ℤ) :
    h (A + s • B + t • C) = h A + s ^ 2 * h B + t ^ 2 * h C + s * pairing h A B + t * pairing h A C +
      s * t * pairing h B C := by
  rw [add h, add h, law.zsmul, law.zsmul, law.pairing_add_left, law.pairing_zsmul_right, law.pairing_zsmul_right,
    law.pairing_zsmul_left, law.pairing_zsmul_right]
  ring

end Pairing

end Vjl.Heights
