/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.PointCountSemiautomatic
import Vjl.Proof.Logic.Verify
import NumberTheory.PrimeResidues

open PointCountSemiautomatic.Specs renaming counted → specCounted
open PointCountSemiautomatic.Specs renaming euler → specEuler
open PointCountSemiautomatic.Specs renaming is_prime → specIsPrime
open PointCountSemiautomatic.Specs renaming naive_count → specNaiveCount
open PointCountSemiautomatic.Specs renaming rhs → specRhs
open PointCountSemiautomatic.Specs.rhs renaming ok → specRhsDefined
open Vjl Vjl.Logic Vjl.PrimeResidues

namespace PointCountSemiautomatic

theorem counted_zero (p a b : Int) : specCounted p a b 0 = 0 := by simp [specCounted]

theorem counted_succ (p a b x : Int) (h : 0 ≤ x) :
    specCounted p a b (x + 1) = specCounted p a b x + specEuler p ((x * x * x + a * x + b).fmod p) := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, x = n := ⟨x.toNat, by lia⟩
  by_cases hn : n = 0
  · subst hn; simp [specCounted, irange, specRhs]
  · simp [specCounted, irange, List.range_succ, specRhs, pow_succ]
    lia

theorem euler_zero (p r : Int) (h : r = 0) : specEuler p r = 1 := by simp [specEuler, h]

theorem euler_one (p r : Int) (hr : ¬r = 0) (hp : p ≠ 0) (hd : 0 ≤ (p - 1).fdiv 2)
    (h : (r ^ ((p - 1).fdiv 2).toNat).fmod p = 1) : specEuler p r = 2 := by simp [specEuler, *]

theorem euler_none (p r : Int) (hr : ¬r = 0) (h : ¬(r ^ ((p - 1).fdiv 2).toNat).fmod p = 1) :
    specEuler p r = 0 := by simp [specEuler, *]

theorem naive_eq (p a b : Int) (hp : specIsPrime p) (h3 : 3 ≤ p) :
    specNaiveCount p a b = 1 + specCounted p a b p := by
  obtain ⟨q, rfl⟩ : ∃ q : Nat, p = q := ⟨p.toNat, by lia⟩
  have : Fact q.Prime := ⟨prime_of_trial_division (by exact_mod_cast hp.1) (fun d hd => hp.2 d hd)⟩
  have hd : 0 ≤ ((q : Int) - 1).fdiv 2 := by rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]; lia
  unfold specNaiveCount specCounted
  rw [ite_eq_right (by lia)]
  congr 2
  refine List.map_congr_left fun x _ => ?_
  have hb : 0 ≤ specRhs x a b q ∧ specRhs x a b q < q := (fmod_bounds _ _).1 (by lia)
  simp only [specRhsDefined, ne_eq, show ((q : Int) = 0) = False by simp; lia,
    not_false_eq_true, true_and]
  rw [count_square_roots q (by lia) _ hb.1 hb.2, specEuler, Int.fmod_eq_emod_of_nonneg _ (by lia : (0 : Int) ≤ q)]
  simp [hd, show q ≠ 0 by lia]

theorem naive_last (p a b x : Int) (h0 : 0 ≤ x) (h1 : x < p) (h2 : ¬x + 1 < p) (hp : specIsPrime p)
    (h3 : 3 ≤ p) : specCounted p a b x + specEuler p ((x * x * x + a * x + b).fmod p) = specNaiveCount p a b - 1 := by
  have := counted_succ p a b x h0
  rw [show x + 1 = p by lia] at this
  rw [naive_eq p a b hp h3]; lia

vjl_program

theorem verified : Claims := by
  vjl_verify for power_mod [fmod_sqmul_odd, fmod_sqmul_even, fmod_pow_last, fdiv_two_pos, fmod_pow_zero]
    for point_count [counted_zero, counted_succ, naive_last, euler_zero, euler_one, euler_none]

end PointCountSemiautomatic
