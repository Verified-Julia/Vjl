/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl
import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

noncomputable section
open Vjl
open scoped Classical

private abbrev boundary := Binary64.ofBits 0x4340000000000000
private abbrev one := Binary64.ofBits 0x3ff0000000000000

private theorem rounded_add : boundary.add one = boundary := by decide +kernel
private theorem finite_boundary : boundary.isFinite = true := by decide
private theorem finite_zero : (Binary64.ofBits 0x8000000000000000).isFinite = true := by decide
private theorem value_zero : (Binary64.ofBits 0x8000000000000000).toRat = 0 := by
  have zero : (Binary64.ofBits 0x8000000000000000).significand = 0 := by decide
  simp [Binary64.toRat, zero]
private theorem infinite : (Binary64.ofBits 0x7ff0000000000000).isFinite = false := by decide
private theorem nan : (Binary64.ofBits 0x7ff8000000000000).isFinite = false := by decide

macro "check_real" : tactic => `(tactic|
  (norm_num [Contract.Expr.denote, Contract.Outcome.Holds, Contract.Outcome.Refutes,
      Contract.Outcome.bind, Contract.Outcome.pure, Contract.Outcome.checked,
      Contract.Outcome.quantify, Contract.FloatBinary.apply, Set.mem_Icc, rounded_add,
      finite_boundary, finite_zero, value_zero, infinite, nan, Real.Gamma_one] <;>
    first | (refine ⟨(2 : ℕ), ?_⟩; norm_num; done) |
      (refine ⟨(1/2 : ℝ), ?_⟩; norm_num; done) | (intros; nlinarith)))

