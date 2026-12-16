/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Gamma64
import Gamma64.DomainModel
import Binary64.Round.Execution
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic GammaUnit

namespace Gamma64

private theorem series_step (p q j : Int) (hj : 0 < j) (hi : j ≤ 256) :
    (q * (scale + 64 * fixedSeries p q (256-j).toNat j.toNat)).fdiv (j*q+p) =
      fixedSeries p q (256-(j-1)).toNat (j-1).toNat := by
  have count : (256-(j-1)).toNat = (256-j).toNat + 1 := by lia
  have index : (j-1).toNat + 1 = j.toNat := by lia
  rw [count, fixedSeries, index, Int.toNat_of_nonneg (by lia : 0 ≤ j)]

private theorem exp_step (p q k : Int) (hk : 0 < k) (hi : k ≤ 31) :
    scale + (logTwo * p * fixedExp p q (31-k).toNat k.toNat).fdiv (scale*q*k) =
      fixedExp p q (31-(k-1)).toNat (k-1).toNat := by
  have count : (31-(k-1)).toNat = (31-k).toNat + 1 := by lia
  have index : (k-1).toNat + 1 = k.toNat := by lia
  rw [count, fixedExp, index, Int.toNat_of_nonneg (by lia : 0 ≤ k)]

structure SeriesLoop (p q j acc width : Int) : Prop where
  lower : 0 ≤ j
  upper : j ≤ 256
  width_eq : width = scale
  series_eq : acc = fixedSeries p q (256-j).toNat j.toNat

structure ExpLoop (p q k expterm series width : Int) : Prop where
  lower : 0 ≤ k
  upper : k ≤ 31
  width_eq : width = scale
  exp_eq : expterm = fixedExp p q (31-k).toNat k.toNat
  series_eq : series = fixedSeries p q 256 0

vjl_spec gamma_unit_fixed
  ensures result = GammaUnit.unitKernel p q

vjl_loop gamma_unit_fixed.loop1
  invariant SeriesLoop p q j series scale
  decreasing j

vjl_loop gamma_unit_fixed.loop2
  invariant ExpLoop p q k expterm series scale
  decreasing k

structure ProductLoop (start step n j acc : Int) : Prop where
  lower : 0 ≤ j
  upper : j ≤ n
  acc_eq : acc = GammaUnit.product start step j.toNat

vjl_spec gamma_product
  requires 0 ≤ n ∧ n ≤ 512
  ensures result = GammaUnit.product start step n.toNat

vjl_loop gamma_product.loop1
  invariant ProductLoop start step n j product
  decreasing n-j

vjl_spec gamma_reduced_ratio
  ensures (result.1, result.2.1) = GammaUnit.reducedRatio k p q

vjl_spec round_binary64
  ensures result = Binary64.Round.rounded num den

vjl_loop round_binary64.loop1
  invariant Binary64.Round.Search num den scaled lo hi
  decreasing hi-lo

vjl_spec gamma64
  ensures result = gammaValue x

vjl_spec gamma_from_dyadic
  requires 0 < denominator
  ensures result = fromDyadic numerator denominator

vjl_program

theorem gamma_unit_fixed.proof : gamma_unit_fixed.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  all_goals try vjl_close2
  case «gamma_unit_fixed.entry.inv.loop1.series_eq» => rfl
  case «gamma_unit_fixed.loop1.inv.loop1.series_eq» =>
    rw [width_eq, series_eq]; exact series_step p q j ‹0 < j› upper
  case «gamma_unit_fixed.loop1.inv.loop2.exp_eq» => exact width_eq
  case «gamma_unit_fixed.loop1.inv.loop2.series_eq» => simpa [show j = 0 by lia] using series_eq
  case «gamma_unit_fixed.loop2.div(scale,q,k)» =>
    change scale*q*k ≠ 0
    rw [width_eq]; positivity
  case «gamma_unit_fixed.loop2.inv.loop2.exp_eq» =>
    rw [width_eq, exp_eq]; exact exp_step p q k ‹0 < k› upper
  case «gamma_unit_fixed.loop2.post.fld(expterm,series,scale)» =>
    rw [width_eq, exp_eq, series_eq, show k = 0 by lia]
    rfl

theorem gamma_product.proof : gamma_product.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  all_goals try vjl_close2

  case «gamma_product.entry.inv.loop1.acc_eq» => rfl
  case «gamma_product.loop1.inv.loop1.acc_eq» =>
    rw [acc_eq, show (j+1).toNat = j.toNat+1 by lia, GammaUnit.product, Int.toNat_of_nonneg lower]
  case «gamma_product.loop1.post(product)» => simpa [show j = n by lia] using acc_eq

theorem gamma_reduced_ratio.proof : gamma_reduced_ratio.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  all_goals try vjl_close2

  case «gamma_reduced_ratio.entry.post(_,_)» =>
    subst_vars
    rw [reducedRatio, ite_eq_left ‹0 < k›]
    rfl
  case «gamma_reduced_ratio.entry.post(_,_).2» =>
    subst_vars
    rw [reducedRatio, ite_eq_right ‹¬0 < k›, show (-k+1).toNat = (-k).toNat+1 by lia]
    rfl

private theorem denominator_of_model {k p q a b : Int} (hp : 0 ≤ p) (hpq : p < q) (reg : 0 < k ∨ 0 < p)
    (r : (a,b) = reducedRatio k p q) : 0 < b := by
  have h := (reduced_accuracy hp hpq reg).1
  rwa [← r] at h

private theorem finished_middle (n d : Int) (a b : Int)
    (normal : ¬(n.fdiv d ≤ 0 ∧ n-n.fdiv d*d = 0)) (hi : ¬172 ≤ n.fdiv d) (lo : ¬n.fdiv d < -512)
    (r : (a,b) = reducedRatio (n.fdiv d) (n-n.fdiv d*d) d) : Binary64.Round.rounded a b = fromDyadic n d := by
  rw [fromDyadic, ite_eq_right normal, ite_eq_right hi, ite_eq_right lo, ← r]

theorem gamma_from_dyadic.proof : gamma_from_dyadic.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  all_goals try vjl_close2
  all_goals have bounds := remainder_bounds numerator denominator pre
  case «gamma_from_dyadic.entry.post()» => rw [fromDyadic, ite_eq_left ⟨by assumption, by assumption⟩]
  case «gamma_from_dyadic.entry.post().3» | «gamma_from_dyadic.entry.post().4» =>
    rw [fromDyadic, ite_eq_right (by tauto), ite_eq_right (by assumption), ite_eq_left (by assumption)]
    simp [Obl, *]
  case «gamma_from_dyadic.entry.pre.gamma_reduced_ratio.2» | «gamma_from_dyadic.entry.pre.gamma_reduced_ratio.2.2» => exact bounds
  case «gamma_from_dyadic.entry.pre.gamma_reduced_ratio.3» => exact Or.inr (lt_of_le_of_ne bounds.1 (Ne.symm (by assumption)))
  case «gamma_from_dyadic.entry.pre.round_binary64» =>
    exact denominator_of_model (k := numerator.fdiv denominator) (a := res.1) bounds.1 bounds.2
      (Or.inr (lt_of_le_of_ne bounds.1 (Ne.symm (by assumption)))) gamma_reduced_ratio_post
  case «gamma_from_dyadic.entry.pre.round_binary64.2» =>
    exact denominator_of_model (k := numerator.fdiv denominator) (a := res.1) bounds.1 bounds.2
      (Or.inl (lt_of_not_ge (by assumption))) gamma_reduced_ratio_post
  case «gamma_from_dyadic.entry.post(res)» | «gamma_from_dyadic.entry.post(res).2» =>
    exact round_binary64_post.trans
      (finished_middle _ _ _ _ (by tauto) (by assumption) (by assumption) gamma_reduced_ratio_post)
  case «gamma_from_dyadic.entry.post().5» =>
    rw [fromDyadic, ite_eq_right (by tauto), ite_eq_left (by assumption)]

theorem gamma64.proof : gamma64.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  all_goals try vjl_close2
  case «gamma64.entry.overflow.neg(x)» =>
    have bounds := (x.finite_ratio (by tauto)).exponent_bounds
    exact inRange_i64.mpr ⟨by lia, by lia⟩
  case «gamma64.entry.pre.gamma_from_dyadic» => positivity
  all_goals delta gammaValue
  all_goals simp_all [Obl, Binary64.integerRatio] <;> first | rfl | rw [ite_eq_right (by lia), ite_eq_right (by lia)]

theorem round_binary64.proof : round_binary64.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  all_goals vjl_close2
  case «round_binary64.entry.post()» =>
    change Binary64.infinity true = _
    simp only [Binary64.Round.branch_abs] at *
    rw [Binary64.Round.rounded, ite_eq_left (by assumption), decide_eq_true (by assumption)]
  case «round_binary64.entry.post().2» =>
    change Binary64.infinity false = _
    simp only [Binary64.Round.branch_abs] at *
    rw [Binary64.Round.rounded, ite_eq_left (by assumption), decide_eq_false (by assumption)]
  case «round_binary64.entry.inv.loop1.finite» =>
    simp only [Binary64.Round.branch_abs] at *
    exact lt_of_not_ge (by assumption)
  case «round_binary64.entry.inv.loop1.scaled_eq» => rw [Binary64.Round.branch_abs]; rfl
  case «round_binary64.loop1.inv.loop1.place» =>
    rw [Binary64.Round.shift, dite_eq_left (by assumption), ite_eq_left (by assumption)] at place
    exact place
  case «round_binary64.loop1.inv.loop1.2.place» =>
    rw [Binary64.Round.shift, dite_eq_left (by assumption), ite_eq_right (by assumption)] at place
    exact place
  all_goals
    have output := Binary64.Round.Search.finish ⟨positive, finite, scaled_eq, ⟨lower, ordered, upper, below, above⟩, place⟩ (by assumption)
    clear scaled_eq place below above scaled_def
    simp [Binary64.Round.word, Binary64.Round.mantissa, *] at output
    try simp only [zero_add]
    first | exact output.1 | exact output.2

end Gamma64
