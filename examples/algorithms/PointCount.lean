/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.PointCount
import Vjl.Proof.Logic.Verify
import NumberTheory.PrimeResidues

open PointCount.Specs renaming is_prime → specIsPrime
open PointCount.Specs renaming naive_count → specNaiveCount
open PointCount.Specs renaming rhs → specRhs
open PointCount.Specs.rhs renaming ok → specRhsDefined
open Vjl Vjl.Logic Vjl.PrimeResidues

set_option Elab.async false

namespace PointCount

def pm (p a b k : Int) : Int := a * b ^ k.toNat % p

def cnt (p r : Int) : Int := if r = 0 then 1 else if r ^ ((p - 1).fdiv 2).toNat % p = 1 then 2 else 0

theorem inner_eq (p a b x : Int) (hp : specIsPrime p) (h3 : 3 ≤ p) :
    ((irange 0 (p - 1)).map (fun y => if specRhsDefined x a b p ∧ Int.fmod (y * y) p = specRhs x a b p
      then (1 : Int) else 0)).sum = cnt p ((x * x * x + a * x + b).fmod p) := by
  obtain ⟨q, rfl⟩ : ∃ q : Nat, p = q := ⟨p.toNat, by lia⟩
  have : Fact q.Prime := ⟨prime_of_trial_division (by exact_mod_cast hp.1) (fun d hd => hp.2 d hd)⟩
  have hb := (fmod_bounds (x * x * x + a * x + b) q).1 (by lia)
  simp only [specRhs, specRhsDefined, ne_eq, show ((q : Int) = 0) = False by simp; lia, not_false_eq_true,
    true_and]
  simpa only [cnt, sq] using count_square_roots q (by lia) _ hb.1 hb.2

theorem naive_eq (p a b x : Int) (hp : specIsPrime p) (h3 : 3 ≤ p) (hx : x = p) :
    specNaiveCount p a b =
      1 + ((irange 0 (x - 1)).map (fun t => cnt p ((t * t * t + a * t + b).fmod p))).sum := by
  rw [hx]
  unfold specNaiveCount
  congr 2
  exact List.map_congr_left fun t _ => inner_eq p a b t hp h3

theorem sum_snoc (f : Int → Int) (x : Int) (h : 0 ≤ x) :
    ((irange 0 (x + 1 - 1)).map f).sum = ((irange 0 (x - 1)).map f).sum + f x := by
  rw [show x + 1 - 1 = (x - 1) + 1 by lia, irange_snoc (by lia : 0 ≤ x - 1 + 1)]
  simp

structure PowLoop (r e p k base result : Int) : Prop where
  res_lo : 0 ≤ result
  res_hi : result < p
  base_lo : 0 ≤ base
  base_hi : base < p
  k_lo : 0 ≤ k
  acc : pm p result base k = pm p 1 r e

vjl_spec power_mod
  ensures power_mod.ensures r e p result ∧ result = r ^ e.toNat % p

vjl_loop power_mod.loop1
  invariant PowLoop r e p k base result
  decreasing k

structure CountLoop (p a b x count : Int) : Prop where
  lo : 0 ≤ x
  hi : x ≤ p
  bound : count ≤ 1 + 2 * x
  sum : count = 1 + ((irange 0 (x - 1)).map (fun t => cnt p ((t * t * t + a * t + b).fmod p))).sum

vjl_spec point_count

vjl_loop point_count.loop1
  invariant CountLoop p a b x count
  decreasing p - x

vjl_program

theorem verified : Claims := by
  vjl_verify [fdiv_two_eq]
  case «power_mod.loop1.inv.loop1.acc» =>
    refine Eq.trans ?_ acc
    simpa only [pm, Int.fmod_eq_emod_of_nonneg _ (by lia : 0 ≤ p)] using
      fmod_sqmul_odd p result base k (by lia) ‹k.fmod 2 = 1› k_lo
  case «power_mod.loop1.inv.loop1.2.acc» =>
    refine Eq.trans ?_ acc
    simpa only [pm, Int.fmod_eq_emod_of_nonneg _ (by lia : 0 ≤ p)] using
      fmod_sqmul_even p result base k (by lia) ‹¬k.fmod 2 = 1› k_lo
  case «power_mod.loop1.post(result).2» =>
    simpa [pm, show k = 0 by lia, Int.emod_eq_of_lt res_lo res_hi] using acc
  case «point_count.entry.inv.loop1.sum» => rfl
  case «point_count.loop1.inv.loop1.sum» | «point_count.loop1.inv.loop1.2.sum» | «point_count.loop1.inv.loop1.3.sum» =>
    simp only [Obl, sum_snoc _ _ lo, sum, cnt]
    split_ifs <;> lia
  case «point_count.loop1.post(count).2» => rw [naive_eq p a b x pre₁ pre₂ (by lia)]; exact sum

end PointCount
