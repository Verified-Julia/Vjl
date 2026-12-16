/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Lemmas
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Vjl.PrimeResidues

theorem sum_representatives {A : Type*} [AddCommMonoid A] (p : Nat) [NeZero p] (f : ZMod p → A) :
    ((irange 0 (p - 1)).map (fun i : Int => f i)).sum = ∑ z, f z := by
  have hr : irange 0 ((p : Int) - 1) = (List.range p).map (fun i : Nat => (i : Int)) := by simp [irange]
  rw [hr, List.map_map]
  calc
    _ = ∑ i ∈ Finset.range p, f i := by rw [Finset.sum_eq_multiset_sum]; simp [Function.comp_def]; rfl
    _ = _ := by
      rw [Finset.sum_range]
      cases p with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => exact Finset.sum_congr rfl fun i _ => congrArg f (ZMod.natCast_zmod_val (n := n + 1) i)

theorem prime_of_trial_division {p : Nat} (hp : 2 ≤ p)
    (trials : ∀ d ∈ irange 2 ((p : Int) - 1), (p : Int).fmod d ≠ 0) : p.Prime := by
  refine Nat.prime_def_lt'.mpr ⟨hp, fun m hm hmp hdvd => ?_⟩
  have check := trials m (mem_irange.mpr ⟨by lia, by lia⟩)
  rw [Int.fmod_eq_emod_of_nonneg _ (by positivity)] at check
  exact check (Int.emod_eq_zero_of_dvd (Int.natCast_dvd_natCast.mpr hdvd))

theorem count_square_roots (p : Nat) [Fact p.Prime] (hp : 3 ≤ p) (r : Int) (lo : 0 ≤ r) (hi : r < p) :
    ((irange 0 ((p : Int) - 1)).map (fun y => if (y ^ 2).fmod p = r then (1 : Int) else 0)).sum =
      if r = 0 then 1 else if r ^ (((p : Int) - 1).fdiv 2).toNat % p = 1 then 2 else 0 := by
  have odd := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by lia : p ≠ 2)
  have half : (((p : Int) - 1).fdiv 2).toNat = p / 2 := by
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
    lia
  rw [half]
  have square (y : Int) : (y ^ 2).fmod p = r ↔ (y : ZMod p) ^ 2 = (r : ZMod p) := by
    rw [Int.fmod_eq_emod_of_nonneg _ (by positivity), ← Int.cast_pow, ZMod.intCast_eq_intCast_iff',
      Int.emod_eq_of_lt lo hi]
  have count : ((irange 0 ((p : Int) - 1)).map (fun y => if (y ^ 2).fmod p = r then (1 : Int) else 0)).sum =
      (({x : ZMod p | x ^ 2 = (r : ZMod p)}.toFinset.card : Nat) : Int) := by
    simp_rw [square]
    rw [sum_representatives p (fun y => if y ^ 2 = (r : ZMod p) then 1 else 0)]
    simp [Finset.sum_boole]
  rw [count]
  have hF : ringChar (ZMod p) ≠ 2 := by rw [ZMod.ringChar_zmod_n]; lia
  rw [quadraticChar_card_sqrts hF]
  by_cases hr : r = 0
  · simp [hr]
  · have hr' : (r : ZMod p) ≠ 0 := by
      rw [Ne, ← Int.cast_zero, ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt lo hi]
      · simpa using hr
    have e : (r : ZMod p) ^ (p / 2) = 1 ↔ r ^ (p / 2) % p = 1 := by
      rw [← Int.cast_pow, ← Int.cast_one, ZMod.intCast_eq_intCast_iff',
        Int.emod_eq_of_lt (a := 1) (by lia) (by lia)]
    rw [quadraticChar_eq_pow_of_char_ne_two hF hr', ZMod.card, ite_eq_right hr]
    by_cases h : r ^ (p / 2) % p = 1
    · rw [ite_eq_left (e.mpr h), ite_eq_left h]; rfl
    · rw [ite_eq_right (mt e.mp h), ite_eq_right h]; rfl

end Vjl.PrimeResidues
