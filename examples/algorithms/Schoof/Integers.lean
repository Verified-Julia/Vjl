/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Schoof
import Vjl.Proof.Logic.Verify
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Order.Int.LeastGreatest
import Mathlib.Data.Nat.Sqrt
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

open Schoof.Specs renaming zz_gcd → specGcdInt
open Schoof.Specs renaming zz_prime → specPrime
open Vjl Vjl.Logic
namespace Schoof

theorem realize_int64 : lib_i64__ZZRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_i64__ZZRingElem.spec, lib_i64__ZZRingElem.requires, lib_i64__ZZRingElem.ensures] at hpre ⊢
  obtain ⟨a, arguments, valid, range⟩ := hpre
  exact ⟨_, heap, a, a, arguments, valid, rfl, range, Frame.refl .., rfl⟩

theorem realize_uint64 : lib_u64__ZZRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_u64__ZZRingElem.spec, lib_u64__ZZRingElem.requires, lib_u64__ZZRingElem.ensures] at hpre ⊢
  obtain ⟨a, arguments, valid, range⟩ := hpre
  exact ⟨_, heap, a, a, arguments, valid, rfl, range, Frame.refl .., rfl⟩

def comparison (a b : Int) : Int := if a < b then -1 else if a = b then 0 else 1

theorem comparison_spec (a b : Int) :
    (decide (comparison a b < 0) = decide (a < b)) ∧ (decide (comparison a b = 0) = decide (a = b)) := by
  unfold comparison
  split_ifs with less same
  · simp [less, less.ne]
  · simp [same]
  · simp [less, same]

theorem comparison_range (t : IntTy) (low : t.min ≤ -1) (high : 1 ≤ t.max) (a b : Int) :
    t.InRange (comparison a b) := by
  unfold comparison
  split_ifs
  · exact ⟨low, by lia⟩
  · exact ⟨by lia, by lia⟩
  · exact ⟨by lia, high⟩

theorem realize_compare : lib_cmp__ZZRingElem__ZZRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_cmp__ZZRingElem__ZZRingElem.spec, lib_cmp__ZZRingElem__ZZRingElem.requires, lib_cmp__ZZRingElem__ZZRingElem.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, _⟩ := hpre
  exact ⟨_, heap, a, b, comparison a b, arguments, valid_a, valid_b, rfl,
    comparison_range .i32 (by decide) (by decide) a b, Frame.refl .., comparison_spec a b⟩

theorem realize_compare_signed : lib_cmp__ZZRingElem__i64.Realizable := by
  intro args heap hpre
  dsimp only [lib_cmp__ZZRingElem__i64.spec, lib_cmp__ZZRingElem__i64.requires, lib_cmp__ZZRingElem__i64.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, _⟩ := hpre
  exact ⟨_, heap, a, b, comparison a b, arguments, valid_a, valid_b, rfl,
    comparison_range .i64 (by decide) (by decide) a b, Frame.refl .., comparison_spec a b⟩

theorem realize_compare_unsigned : lib_cmp__ZZRingElem__u64.Realizable := by
  intro args heap hpre
  dsimp only [lib_cmp__ZZRingElem__u64.spec, lib_cmp__ZZRingElem__u64.requires, lib_cmp__ZZRingElem__u64.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, _⟩ := hpre
  exact ⟨_, heap, a, b, comparison a b, arguments, valid_a, valid_b, rfl,
    comparison_range .i64 (by decide) (by decide) a b, Frame.refl .., comparison_spec a b⟩

theorem realize_remainder_unsigned : lib_mod__ZZRingElem__u64.Realizable := by
  intro args heap hpre
  dsimp only [lib_mod__ZZRingElem__u64.spec, lib_mod__ZZRingElem__u64.requires, lib_mod__ZZRingElem__u64.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, nonzero⟩ := hpre
  have low : 0 ≤ b := valid_b.1
  have high : b ≤ IntTy.u64.max := valid_b.2
  have positive : 0 < b := by lia
  have same := Int.fmod_eq_emod_of_nonneg a low
  have nonnegative := Int.emod_nonneg a nonzero
  have below := Int.emod_lt_of_pos a positive
  refine ⟨_, heap, a, b, a.fmod b, arguments, valid_a, valid_b, rfl, ⟨?_, ?_⟩, Frame.refl .., nonzero, rfl⟩
  · change (0 : Int) ≤ a.fmod b
    lia
  · lia

theorem realize_truncated_division : lib_Nemo_tdivrem__ZZRingElem__ZZRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_Nemo_tdivrem__ZZRingElem__ZZRingElem.spec, lib_Nemo_tdivrem__ZZRingElem__ZZRingElem.requires, lib_Nemo_tdivrem__ZZRingElem__ZZRingElem.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, nonzero⟩ := hpre
  exact ⟨_, heap, a, b, (a.tdiv b, a.tmod b), arguments, valid_a, valid_b, rfl, ⟨trivial, trivial⟩,
    Frame.refl .., ⟨nonzero, rfl⟩, rfl⟩

theorem realize_floored_division : lib_Nemo_fdivrem__ZZRingElem__ZZRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_Nemo_fdivrem__ZZRingElem__ZZRingElem.spec, lib_Nemo_fdivrem__ZZRingElem__ZZRingElem.requires, lib_Nemo_fdivrem__ZZRingElem__ZZRingElem.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, nonzero⟩ := hpre
  exact ⟨_, heap, a, b, (a.fdiv b, a.fmod b), arguments, valid_a, valid_b, rfl, ⟨trivial, trivial⟩,
    Frame.refl .., ⟨nonzero, rfl⟩, rfl⟩

theorem gcd_steps_zero (n : Nat) : ∀ a b steps : Int, 0 ≤ b → b ≤ steps → steps.toNat ≤ n →
    Specs.zz_gcd_steps a b steps = 0 → a = 0 ∧ b = 0 := by
  induction n with
  | zero =>
    intro a b steps low bound small value
    have zero : b = 0 := by lia
    rw [Specs.zz_gcd_steps, ite_eq_left (Or.inl zero)] at value
    exact ⟨value, zero⟩
  | succ n step =>
    intro a b steps low bound small value
    by_cases zero : b = 0
    · rw [Specs.zz_gcd_steps, ite_eq_left (Or.inl zero)] at value
      exact ⟨value, zero⟩
    · have positive : 0 < b := by lia
      rw [Specs.zz_gcd_steps, ite_eq_right (by lia)] at value
      have remainder := Int.fmod_nonneg_of_pos a positive
      have below := Int.fmod_lt_of_pos a positive
      exact absurd (step b (a.fmod b) (steps - 1) remainder (by lia) (by lia) value).1 zero

theorem integer_gcd_ne_zero {a b : Int} (nonzero : ¬(a = 0 ∨ b = 0)) : specGcdInt a b ≠ 0 := by
  intro value
  have facts := gcd_steps_zero _ _ _ _ (by split_ifs <;> lia) le_rfl le_rfl value
  refine nonzero (Or.inl ?_)
  have zero := facts.1
  split_ifs at zero <;> lia

theorem realize_lcm : lib_lcm__ZZRingElem__ZZRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_lcm__ZZRingElem__ZZRingElem.spec, lib_lcm__ZZRingElem__ZZRingElem.requires, lib_lcm__ZZRingElem__ZZRingElem.ensures] at hpre ⊢
  obtain ⟨a, b, arguments, valid_a, valid_b, _⟩ := hpre
  exact ⟨_, heap, a, b, _, arguments, valid_a, valid_b, rfl, trivial, Frame.refl ..,
    integer_gcd_ne_zero, rfl⟩

theorem root_bounds {a : Int} (nonnegative : 0 ≤ a) :
    (0 : Int) ≤ (Nat.sqrt a.toNat : Int) ∧ (Nat.sqrt a.toNat : Int) * Nat.sqrt a.toNat ≤ a ∧
      a < ((Nat.sqrt a.toNat : Int) + 1) * ((Nat.sqrt a.toNat : Int) + 1) := by
  have below := Nat.sqrt_le a.toNat
  have above := Nat.lt_succ_sqrt a.toNat
  have cast : ((a.toNat : Nat) : Int) = a := Int.toNat_of_nonneg nonnegative
  refine ⟨by positivity, ?_, ?_⟩
  · rw [← cast]
    exact_mod_cast below
  · rw [← cast]
    exact_mod_cast above

theorem realize_root : lib_isqrt__ZZRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_isqrt__ZZRingElem.spec, lib_isqrt__ZZRingElem.requires, lib_isqrt__ZZRingElem.ensures] at hpre ⊢
  obtain ⟨a, arguments, valid, nonnegative⟩ := hpre
  obtain ⟨low, below, above⟩ := root_bounds nonnegative
  exact ⟨_, heap, a, (Nat.sqrt a.toNat : Int), arguments, valid, rfl, trivial, Frame.refl .., low, below, above⟩

theorem realize_root_remainder : lib_Nemo_isqrtrem__ZZRingElem.Realizable := by
  intro args heap hpre
  dsimp only [lib_Nemo_isqrtrem__ZZRingElem.spec, lib_Nemo_isqrtrem__ZZRingElem.requires, lib_Nemo_isqrtrem__ZZRingElem.ensures] at hpre ⊢
  obtain ⟨a, arguments, valid, nonnegative⟩ := hpre
  obtain ⟨low, below, above⟩ := root_bounds nonnegative
  refine ⟨_, heap, a, ((Nat.sqrt a.toNat : Int), a - (Nat.sqrt a.toNat : Int) * Nat.sqrt a.toNat), arguments,
    valid, rfl, ⟨trivial, trivial⟩, Frame.refl .., low, ?_, ?_, above⟩
  · change a - (Nat.sqrt a.toNat : Int) * Nat.sqrt a.toNat ≥ 0
    lia
  · change (Nat.sqrt a.toNat : Int) * Nat.sqrt a.toNat + (a - (Nat.sqrt a.toNat : Int) * Nat.sqrt a.toNat) = a
    ring

theorem prime_of_nat {n : Nat} (prime : n.Prime) : specPrime (n : Int) := by
  refine ⟨by exact_mod_cast prime.two_le, fun d member => ?_⟩
  rw [mem_irange] at member
  have positive : 0 < d := by lia
  intro zero
  rw [Int.fmod_eq_emod_of_nonneg _ positive.le] at zero
  have divides : d ∣ (n : Int) := Int.dvd_of_emod_eq_zero zero
  have natural : d.toNat ∣ n := by
    have cast : ((d.toNat : Nat) : Int) = d := Int.toNat_of_nonneg positive.le
    rw [← cast] at divides
    exact_mod_cast divides
  rcases (Nat.dvd_prime prime).mp natural with one | same <;> lia

theorem realize_next_prime : lib_Nemo_next_prime__ZZRingElem.Realizable := by
  classical
  intro args heap hpre
  dsimp only [lib_Nemo_next_prime__ZZRingElem.spec, lib_Nemo_next_prime__ZZRingElem.requires, lib_Nemo_next_prime__ZZRingElem.ensures] at hpre ⊢
  obtain ⟨x, arguments, valid, _⟩ := hpre
  have witness : ∃ r : Int, x < r ∧ specPrime r := by
    obtain ⟨n, large, prime⟩ := Nat.exists_infinite_primes (x.toNat + 1)
    exact ⟨n, by lia, prime_of_nat prime⟩
  obtain ⟨r, ⟨larger, prime⟩, least⟩ :=
    Int.exists_least_of_bdd (P := fun r => x < r ∧ specPrime r) ⟨x, fun z h => h.1.le⟩ witness
  refine ⟨_, heap, x, r, arguments, valid, rfl, trivial, Frame.refl .., larger, prime, fun q member => ?_⟩
  rw [mem_irange] at member
  intro other
  have := least q ⟨by lia, other⟩
  lia

theorem realize_modular_inverse : lib_invmod__big__big.Realizable := by
  intro args heap hpre
  dsimp only [lib_invmod__big__big.spec, lib_invmod__big__big.requires, lib_invmod__big__big.ensures] at hpre ⊢
  obtain ⟨a, m, arguments, valid_a, valid_m, large, r, member, inverse⟩ := hpre
  rw [mem_irange] at member
  exact ⟨_, heap, a, m, r, arguments, valid_a, valid_m, rfl, trivial, Frame.refl ..,
    ⟨member.1, by lia⟩, inverse⟩

end Schoof
