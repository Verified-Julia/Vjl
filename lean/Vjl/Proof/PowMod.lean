/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

namespace Vjl.Logic

theorem fmod_two_eq (k : Int) : k.fmod 2 = k % 2 := Int.fmod_eq_emod_of_nonneg _ (by decide)

theorem fdiv_two_eq (k : Int) : k.fdiv 2 = k / 2 := Int.fdiv_eq_ediv_of_nonneg _ (by decide)

theorem emod_pow_emod (a p : Int) (n : Nat) : (a % p) ^ n % p = a ^ n % p := by
  induction n with
  | zero => simp [Int.pow_zero]
  | succ n ih => rw [Int.pow_succ, Int.pow_succ, Int.mul_emod, ih, Int.emod_emod, ← Int.mul_emod]

theorem sq_eq_mul (b : Int) : b ^ 2 = b * b := by rw [Int.pow_succ, Int.pow_one]

theorem fmod_sqmul_odd (p a b k : Int) (hp : 0 < p) (hk : k.fmod 2 = 1) (h0 : 0 ≤ k) :
    ((a * b).fmod p * (b * b).fmod p ^ (k.fdiv 2).toNat).fmod p = (a * b ^ k.toNat).fmod p := by
  rw [fmod_two_eq] at hk
  have e : k.toNat = 2 * (k.fdiv 2).toNat + 1 := by rw [fdiv_two_eq]; lia
  simp only [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hp)]
  rw [Int.mul_emod, emod_pow_emod, Int.emod_emod, ← Int.mul_emod, e, Int.pow_succ, Int.pow_mul, sq_eq_mul,
    Int.mul_comm _ b, Int.mul_assoc]
  rw [Int.mul_comm b, Int.mul_assoc]

theorem fmod_sqmul_even (p a b k : Int) (hp : 0 < p) (hk : ¬k.fmod 2 = 1) (h0 : 0 ≤ k) :
    (a * (b * b).fmod p ^ (k.fdiv 2).toNat).fmod p = (a * b ^ k.toNat).fmod p := by
  rw [fmod_two_eq] at hk
  have e : k.toNat = 2 * (k.fdiv 2).toNat := by rw [fdiv_two_eq]; lia
  simp only [Int.fmod_eq_emod_of_nonneg _ (Int.le_of_lt hp)]
  rw [Int.mul_emod, emod_pow_emod, ← Int.mul_emod, e, Int.pow_mul, sq_eq_mul]

theorem fmod_pow_last (a b k p : Int) (hk : 0 < k) (h : ¬0 < k.fdiv 2) :
    (a * b ^ k.toNat).fmod p = (a * b).fmod p := by
  rw [fdiv_two_eq] at h
  rw [show k.toNat = 1 by lia, Int.pow_one]

theorem fdiv_two_pos (k : Int) (hk : 0 < k) (h : ¬k.fmod 2 = 1) : 0 < k.fdiv 2 := by
  rw [fmod_two_eq] at h; rw [fdiv_two_eq]; lia

theorem fmod_pow_zero (r e p : Int) (he : e = 0) (hp : 1 < p) : (r ^ e.toNat).fmod p = 1 := by
  subst he
  rw [Int.fmod_eq_emod_of_nonneg _ (by lia), show (0 : Int).toNat = 0 from rfl, Int.pow_zero]
  exact Int.emod_eq_of_lt (by decide) hp

end Vjl.Logic
