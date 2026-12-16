/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.KeyEquation

open Polynomial

noncomputable section

namespace ReedSolomon

variable {F : Type*} [Field F]

def KeyPair.spans (a b : KeyPair F) (s : F[X]) (n : ℕ) : Prop :=
  ∀ c : KeyPair F, c.valid s n → ∃ u v : F[X],
    c.locator = u * a.locator + v * b.locator ∧ c.evaluator = u * a.evaluator + v * b.evaluator

structure EuclidInvariant (s : F[X]) (n t : ℕ) (upper lower : KeyPair F) : Prop where
  descending : lower.evaluator.natDegree ≤ upper.evaluator.natDegree
  unfinished : t ≤ upper.evaluator.natDegree
  upper_bound : upper.locator.natDegree + lower.evaluator.natDegree ≤ n
  lower_bound : lower.locator.natDegree + upper.evaluator.natDegree ≤ n
  upper_valid : upper.valid s n
  lower_valid : lower.valid s n
  independent : upper.det lower ≠ 0
  spans : upper.spans lower s n

namespace EuclidInvariant

variable {s : F[X]} {n t : ℕ} {a b : KeyPair F}

theorem initial {s : F[X]} {n t : ℕ} (ht : t ≤ n) (hs : s.natDegree ≤ n) :
    EuclidInvariant s n t ⟨0, X ^ n⟩ ⟨1, s⟩ := by
  constructor
  · simpa using hs
  · simpa using ht
  · simpa using hs
  · simp
  · simp [KeyPair.valid, KeyPair.residual]
  · simp [KeyPair.valid, KeyPair.residual]
  · simp [KeyPair.det]
  · intro c ⟨u, hu⟩
    change c.locator * s - c.evaluator = X ^ n * u at hu
    exact ⟨-u, c.locator, by simp, by linear_combination -hu⟩

def leadingTerm (p q : F[X]) : F[X] :=
  C (p.leadingCoeff / q.leadingCoeff) * X ^ (p.natDegree - q.natDegree)

theorem cancel_degree {p q : F[X]} (pn : p ≠ 0) (qn : q ≠ 0)
    (order : q.natDegree ≤ p.natDegree) :
    (p - leadingTerm p q * q).degree < p.degree := by
  have vc : p.leadingCoeff / q.leadingCoeff ≠ 0 :=
    div_ne_zero (leadingCoeff_ne_zero.mpr pn) (leadingCoeff_ne_zero.mpr qn)
  have vne : leadingTerm p q ≠ 0 := mul_ne_zero (C_ne_zero.mpr vc) (pow_ne_zero _ X_ne_zero)
  apply degree_sub_lt _ pn
  · simp [leadingTerm, leadingCoeff_mul, leadingCoeff_ne_zero.mpr qn]
  · rw [degree_eq_natDegree pn, degree_eq_natDegree (mul_ne_zero vne qn), natDegree_mul vne qn,
      leadingTerm, natDegree_C_mul_X_pow _ _ vc, Nat.sub_add_cancel order]

private theorem spans_reduce {a b : KeyPair F} {s : F[X]} {n : ℕ}
    (h : a.spans b s n) (q : F[X]) : (a.reduce b q).spans b s n := by
  intro c hc
  obtain ⟨u, v, hu, hv⟩ := h c hc
  refine ⟨u, v + u * q, ?_, ?_⟩
  · rw [hu]
    unfold KeyPair.reduce
    ring
  · rw [hv]
    unfold KeyPair.reduce
    ring

private theorem spans_swap {a b : KeyPair F} {s : F[X]} {n : ℕ} (h : a.spans b s n) :
    b.spans a s n := by
  intro c hc
  obtain ⟨u, v, hu, hv⟩ := h c hc
  exact ⟨v, u, by rwa [add_comm], by rwa [add_comm]⟩

private theorem reduced_det (a b : KeyPair F) (q : F[X]) : (a.reduce b q).det b = a.det b := by
  unfold KeyPair.reduce KeyPair.det
  ring

private theorem swap_det (a b : KeyPair F) : b.det a = -a.det b := by
  unfold KeyPair.det
  ring

private theorem locator_bound (h : EuclidInvariant s n t a b) :
    (a.reduce b (leadingTerm a.evaluator b.evaluator)).locator.natDegree +
      b.evaluator.natDegree ≤ n := by
  let q := leadingTerm a.evaluator b.evaluator
  have qdeg : q.natDegree ≤ a.evaluator.natDegree - b.evaluator.natDegree :=
    natDegree_C_mul_X_pow_le _ _
  have d1 := h.upper_bound
  have d2 := h.lower_bound
  have desc := h.descending
  have lower := @natDegree_mul_le F _ q b.locator
  have sub := natDegree_sub_le a.locator (q * b.locator)
  change (a.locator - q * b.locator).natDegree + _ ≤ n
  have mx : max a.locator.natDegree (q * b.locator).natDegree ≤ n - b.evaluator.natDegree :=
    max_le (by lia) (by lia)
  lia

theorem reduce_upper (h : EuclidInvariant s n t a b) (go : t ≤ b.evaluator.natDegree)
    (drop : (a.reduce b (leadingTerm a.evaluator b.evaluator)).evaluator.natDegree ≤
      a.evaluator.natDegree)
    (stay : b.evaluator.natDegree ≤
      (a.reduce b (leadingTerm a.evaluator b.evaluator)).evaluator.natDegree) :
    EuclidInvariant s n t (a.reduce b (leadingTerm a.evaluator b.evaluator)) b := by
  exact ⟨stay, go.trans stay, locator_bound h, (Nat.add_le_add_left drop _).trans h.lower_bound,
    KeyPair.valid_reduce h.upper_valid h.lower_valid _, h.lower_valid,
    by rw [reduced_det]; exact h.independent, spans_reduce h.spans _⟩

theorem exchange (h : EuclidInvariant s n t a b) (go : t ≤ b.evaluator.natDegree)
    (switch : (a.reduce b (leadingTerm a.evaluator b.evaluator)).evaluator.natDegree ≤
      b.evaluator.natDegree) :
    EuclidInvariant s n t b (a.reduce b (leadingTerm a.evaluator b.evaluator)) := by
  exact ⟨switch, go, (Nat.add_le_add_left (switch.trans h.descending) _).trans h.lower_bound,
    locator_bound h, h.lower_valid, KeyPair.valid_reduce h.upper_valid h.lower_valid _,
    by rw [swap_det, neg_ne_zero, reduced_det]; exact h.independent,
    spans_swap (spans_reduce h.spans _)⟩

theorem finish (h : EuclidInvariant s (2 * t) t a b) {k : ℕ} {answer : KeyPair F}
    (sol : LocatorSolution s (2 * t) k answer) (small : k ≤ t)
    (stopped : b.evaluator.degree < (t : WithBot ℕ)) :
    b.locator.coeff 0 ≠ 0 ∧ C (b.locator.coeff 0)⁻¹ * b.locator = answer.locator := by
  have hu := h.unfinished
  have hl := h.lower_bound
  have limited : b.bounded t := ⟨by lia, stopped⟩
  have equal := KeyPair.det_zero h.lower_valid sol.valid limited sol.bounded (by lia)
  obtain ⟨u, v, hlocus, hvalue⟩ := h.spans answer sol.valid
  have uzero : u * a.det b = 0 := by
    rw [← neg_zero, ← equal]
    unfold KeyPair.det
    rw [hlocus, hvalue]
    ring
  have uz := (mul_eq_zero.mp uzero).resolve_right h.independent
  simp only [uz, zero_mul, zero_add] at hlocus hvalue
  have vu : IsUnit v :=
    sol.coprime.isUnit_of_dvd' ⟨_, hlocus⟩ ⟨_, hvalue⟩
  have vconst := eq_C_of_natDegree_eq_zero (natDegree_eq_zero_of_isUnit vu)
  have one := sol.normalized
  rw [hlocus, mul_coeff_zero] at one
  have bn : b.locator.coeff 0 ≠ 0 := fun bz => by simp [bz] at one
  refine ⟨bn, ?_⟩
  have veq : v.coeff 0 = (b.locator.coeff 0)⁻¹ := by
    calc
      _ = v.coeff 0 * b.locator.coeff 0 * (b.locator.coeff 0)⁻¹ := by
        rw [mul_assoc, mul_inv_cancel₀ bn, mul_one]
      _ = _ := by rw [one, one_mul]
  calc
    C (b.locator.coeff 0)⁻¹ * b.locator = v * b.locator := by rw [← veq, ← vconst]
    _ = answer.locator := hlocus.symm

end EuclidInvariant

end ReedSolomon
