/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import SpougeGamma.Accuracy
import Vjl.Proof.Logic.Verify

namespace SpougeGamma

open Vjl Vjl.Logic

structure Scaling (n k : Int) (acc base x : Binary64) : Prop where
  lower : 1 ≤ n
  upper : n ≤ 32
  nonnegative : 0 ≤ k
  argument : x = halfArgument n
  remaining : power k acc base = factor n

vjl_spec spouge_gamma_half
  ensures result = spougeHalf n
vjl_loop spouge_gamma_half.loop1
  invariant Scaling n power factor base x
  decreasing power
vjl_spec spouge_gamma_interval
  ensures result = (lowerEndpoint (spougeHalf n), upperEndpoint (spougeHalf (n + 1)), ())
vjl_program

private theorem finished {n k : Int} {acc base x : Binary64} (stop : ¬0 < k)
    (argument : x = halfArgument n) (remaining : power k acc base = factor n) :
    acc.mul (spougeSum x) = spougeHalf n := by
  rw [power, dite_eq_right stop] at remaining
  rw [argument, remaining]
  rfl

theorem spouge_gamma_half.proof : spouge_gamma_half.Obligations := by
  vjl_auto2
  case «spouge_gamma_half.entry.domain(n)» => exact (checked_node pre₁ pre₂).2.2
  case «spouge_gamma_half.entry.inv.loop1.argument» => rfl
  case «spouge_gamma_half.entry.inv.loop1.remaining» => rfl
  case «spouge_gamma_half.loop1.inv.loop1.remaining» =>
    rw [SpougeGamma.power, dite_eq_left ‹0 < power›, ite_eq_left ‹power.tmod 2 = 1›] at remaining
    exact remaining
  case «spouge_gamma_half.loop1.inv.loop1.2.remaining» =>
    rw [SpougeGamma.power, dite_eq_left ‹0 < power›, ite_eq_right ‹¬power.tmod 2 = 1›] at remaining
    exact remaining
  case «spouge_gamma_half.loop1.post(factor,x)» => exact finished ‹¬0 < power› argument remaining

theorem spouge_gamma_interval.proof : spouge_gamma_interval.Obligations := by
  vjl_auto2
  case «spouge_gamma_interval.entry.post(_,_)» => subst_vars; rfl

end SpougeGamma
