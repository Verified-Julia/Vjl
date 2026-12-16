/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic

open Polynomial

noncomputable section

namespace ReedSolomon

structure KeyPair (F : Type*) [Field F] where
  locator : F[X]
  evaluator : F[X]

namespace KeyPair

variable {F : Type*} [Field F]

def residual (a : KeyPair F) (s : F[X]) : F[X] :=
  a.locator * s - a.evaluator

def valid (a : KeyPair F) (s : F[X]) (n : ℕ) : Prop :=
  X ^ n ∣ a.residual s

def bounded (a : KeyPair F) (span : ℕ) : Prop :=
  a.locator.natDegree ≤ span ∧ a.evaluator.degree < (span : WithBot ℕ)

def det (a b : KeyPair F) : F[X] :=
  a.locator * b.evaluator - a.evaluator * b.locator

def reduce (a b : KeyPair F) (q : F[X]) : KeyPair F :=
  ⟨a.locator - q * b.locator, a.evaluator - q * b.evaluator⟩

def scale (q : F[X]) (a : KeyPair F) : KeyPair F :=
  ⟨q * a.locator, q * a.evaluator⟩

theorem residual_reduce (a b : KeyPair F) (q s : F[X]) :
    (a.reduce b q).residual s = a.residual s - q * b.residual s := by
  unfold reduce residual
  ring

theorem residual_scale (a : KeyPair F) (q s : F[X]) :
    (a.scale q).residual s = q * a.residual s := by
  unfold scale residual
  ring

theorem valid_reduce {a b : KeyPair F} {s : F[X]} {n : ℕ}
    (ha : a.valid s n) (hb : b.valid s n) (q : F[X]) :
    (a.reduce b q).valid s n := by
  show X ^ n ∣ _
  rw [residual_reduce]
  exact dvd_sub ha (dvd_mul_of_dvd_right hb q)

theorem valid_shorter {a : KeyPair F} {s : F[X]} {m n : ℕ} (hmn : m ≤ n)
    (h : a.valid s n) : a.valid s m :=
  (pow_dvd_pow X hmn).trans h

theorem valid_succ {a : KeyPair F} {s : F[X]} {n : ℕ} (h : a.valid s n)
    (hc : (a.residual s).coeff n = 0) : a.valid s (n + 1) := by
  apply X_pow_dvd_iff.mpr
  intro i hi
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hi | rfl
  · exact X_pow_dvd_iff.mp h i hi
  · exact hc

theorem valid_shift {a : KeyPair F} {s : F[X]} {n : ℕ} (h : a.valid s n) :
    (a.scale X).valid s (n + 1) := by
  obtain ⟨u, hu⟩ := h
  refine ⟨u, ?_⟩
  rw [residual_scale, hu, pow_succ']
  ring

theorem det_residual (a b : KeyPair F) (s : F[X]) :
    a.det b = a.residual s * b.locator - b.residual s * a.locator := by
  unfold det residual
  ring

theorem dvd_det {a b : KeyPair F} {s : F[X]} {n : ℕ}
    (ha : a.valid s n) (hb : b.valid s n) : X ^ n ∣ a.det b := by
  rw [det_residual a b s]
  exact dvd_sub (dvd_mul_of_dvd_left ha _) (dvd_mul_of_dvd_left hb _)

theorem degree_mul_lt_of_le_of_lt {p q : F[X]} {m n : ℕ}
    (hp : p.natDegree ≤ m) (hq : q.degree < (n : WithBot ℕ)) :
    (p * q).degree < ((m + n : ℕ) : WithBot ℕ) := by
  by_cases zero : q = 0
  · simp [zero]
  have lt := hq
  rw [degree_eq_natDegree zero] at lt
  have hn : q.natDegree < n := WithBot.coe_lt_coe.mp lt
  exact degree_le_natDegree.trans_lt (WithBot.coe_lt_coe.mpr <|
    natDegree_mul_le.trans_lt (Nat.add_lt_add_of_le_of_lt hp hn))

theorem degree_det_lt {a b : KeyPair F} {r k : ℕ} (ha : a.bounded r)
    (hb : b.bounded k) : (a.det b).degree < ((r + k : ℕ) : WithBot ℕ) := by
  apply (degree_sub_le _ _).trans_lt
  apply max_lt
  · exact degree_mul_lt_of_le_of_lt ha.1 hb.2
  · rw [mul_comm, Nat.add_comm]
    exact degree_mul_lt_of_le_of_lt hb.1 ha.2

theorem det_zero {a b : KeyPair F} {s : F[X]} {r k n : ℕ}
    (ha : a.valid s n) (hb : b.valid s n) (da : a.bounded r)
    (db : b.bounded k) (h : r + k ≤ n) : a.det b = 0 := by
  by_contra ne
  have lower := degree_le_of_dvd (dvd_det ha hb) ne
  rw [degree_X_pow] at lower
  exact (not_lt_of_ge (le_trans (WithBot.coe_le_coe.mpr h) lower)) (degree_det_lt da db)

theorem coeff_mul_at_order {p q : F[X]} {n : ℕ} (h : X ^ n ∣ p) :
    (p * q).coeff n = p.coeff n * q.coeff 0 := by
  obtain ⟨k, rfl⟩ := h
  simp [mul_assoc, coeff_X_pow_mul', mul_coeff_zero]

theorem order_lt_of_discrepancy {a b : KeyPair F} {s : F[X]} {n r k : ℕ}
    (ha : a.valid s n) (hb : b.valid s (n + 1)) (da : a.bounded r)
    (db : b.bounded k) (norm : b.locator.coeff 0 = 1)
    (hne : (a.residual s).coeff n ≠ 0) : n < r + k := by
  by_contra! h
  have zero := det_zero ha (valid_shorter (Nat.le_succ n) hb) da db h
  rw [det_residual a b s, sub_eq_zero] at zero
  have dvd : X ^ (n + 1) ∣ a.residual s * b.locator :=
    zero ▸ dvd_mul_of_dvd_left hb _
  have atn := X_pow_dvd_iff.mp dvd n (Nat.lt_succ_self n)
  rw [coeff_mul_at_order ha, norm, mul_one] at atn
  exact hne atn

end KeyPair

structure LocatorSolution {F : Type*} [Field F] (s : F[X]) (n order : ℕ)
    (answer : KeyPair F) : Prop where
  valid : answer.valid s n
  degree : answer.locator.natDegree = order
  evaluator_degree : answer.evaluator.degree < (order : WithBot ℕ)
  normalized : answer.locator.coeff 0 = 1
  coprime : IsCoprime answer.locator answer.evaluator

namespace LocatorSolution

variable {F : Type*} [Field F] {s : F[X]} {n order : ℕ} {a : KeyPair F}

theorem bounded (h : LocatorSolution s n order a) : a.bounded order :=
  ⟨h.degree.le, h.evaluator_degree⟩

theorem locator_dvd {b : KeyPair F} (h : LocatorSolution s n order a)
    (hz : b.det a = 0) : a.locator ∣ b.locator := by
  apply h.coprime.dvd_of_dvd_mul_right
  unfold KeyPair.det at hz
  rw [sub_eq_zero.mp hz]
  exact dvd_mul_left _ _

theorem eq_of_bounded {b : KeyPair F} {span : ℕ} (h : LocatorSolution s n order a)
    (valid : b.valid s n) (bound : b.bounded span) (small : span ≤ order)
    (enough : span + order ≤ n) (normal : b.locator.coeff 0 = 1) :
    b.locator = a.locator := by
  have hz := KeyPair.det_zero valid h.valid bound h.bounded enough
  obtain ⟨q, hq⟩ := h.locator_dvd hz
  have ne : b.locator ≠ 0 := fun z => by simp [z] at normal
  have an : a.locator ≠ 0 := fun z => ne (by rw [hq, z, zero_mul])
  have qn : q ≠ 0 := fun z => ne (by rw [hq, z, mul_zero])
  have hd := bound.1
  rw [hq, natDegree_mul an qn, h.degree] at hd
  have qconst := eq_C_of_natDegree_eq_zero (show q.natDegree = 0 by lia)
  have qone := normal
  rw [hq, mul_coeff_zero, h.normalized, one_mul] at qone
  rw [hq, qconst, qone, C_1, mul_one]

end LocatorSolution

end ReedSolomon
