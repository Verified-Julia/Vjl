/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gamma.BohrMollerup
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Gen.SpougeGamma
import SpougeGamma.Model
import Numerical.RelativeError

namespace SpougeGamma

open Vjl

abbrev asRat := Vjl.Binary64.toRat

def sqrtPiLower : ℚ := 17724538509055160272 / 10 ^ 19

def sqrtPiUpper : ℚ := 17724538509055160274 / 10 ^ 19

theorem sqrt_pi_bounds : (sqrtPiLower : ℝ) ≤ Real.sqrt Real.pi ∧
    Real.sqrt Real.pi ≤ (sqrtPiUpper : ℝ) := by
  have square := Real.sq_sqrt Real.pi_pos.le
  have positive := Real.sqrt_nonneg Real.pi
  constructor
  · have lower := Real.pi_gt_d20
    norm_num [sqrtPiLower] at ⊢
    nlinarith
  · have upper := Real.pi_lt_d20
    norm_num [sqrtPiUpper] at ⊢
    nlinarith

def gammaBound (root : ℚ) : ℕ → ℚ
  | 0 => 0
  | 1 => root
  | 2 => 1
  | n + 3 => ((n + 1 : ℕ) : ℚ) / 2 * gammaBound root (n + 1)

theorem gamma_bounds (n : ℕ) (hn : 0 < n) :
    (gammaBound sqrtPiLower n : ℝ) ≤ Real.Gamma (n / 2) ∧
      Real.Gamma (n / 2) ≤ (gammaBound sqrtPiUpper n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain _ | _ | _ | n := n
    · exact False.elim (Nat.lt_irrefl _ hn)
    · simpa [-one_div, gammaBound, Real.Gamma_one_half_eq] using sqrt_pi_bounds
    · norm_num [gammaBound, Real.Gamma_one]
    · have previous := ih (n + 1) (by lia) (by lia)
      have step : ((n + 3 : ℕ) : ℝ) / 2 = ((n + 1 : ℕ) : ℝ) / 2 + 1 := by
        push_cast
        ring
      change (gammaBound sqrtPiLower (n + 3) : ℝ) ≤ Real.Gamma (((n + 3 : ℕ) : ℝ) / 2) ∧ _
      rw [step, Real.Gamma_add_one (by positivity)]
      constructor
      · simpa only [gammaBound, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          using mul_le_mul_of_nonneg_left previous.1 (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2)
      · simpa only [gammaBound, Rat.cast_mul, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat]
          using mul_le_mul_of_nonneg_left previous.2 (by positivity : 0 ≤ ((n + 1 : ℕ) : ℝ) / 2)

def relativeTolerance (n : ℕ) : ℚ :=
  if n ≤ 4 then 2 / 10 ^ 14 else if n ≤ 16 then 12 / 10 ^ 14 else 23 / 10 ^ 14

def lowerEndpoint (v : Binary64) : Binary64 := v.mul (Binary64.ofBits 0x3fefffffffffe000)

def upperEndpoint (v : Binary64) : Binary64 := v.mul (Binary64.ofBits 0x3ff0000000001000)

def EnclosesNode (n : ℕ) (v : Binary64) : Prop :=
  (lowerEndpoint v).isFinite = true ∧ (upperEndpoint v).isFinite = true ∧
    asRat (lowerEndpoint v) ≤ gammaBound sqrtPiLower n ∧
    gammaBound sqrtPiUpper n ≤ asRat (upperEndpoint v)

instance (n : ℕ) (v : Binary64) : Decidable (EnclosesNode n v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem encloses_between {n : ℕ} (hn : 4 ≤ n) {left right : Binary64}
    (hl : EnclosesNode n left) (hr : EnclosesNode (n + 1) right) {x : ℝ}
    (hx : x ∈ Set.Icc ((n : ℝ) / 2) (((n + 1 : ℕ) : ℝ) / 2)) :
    (asRat (lowerEndpoint left) : ℝ) ≤ Real.Gamma x ∧ Real.Gamma x ≤ (asRat (upperEndpoint right) : ℝ) := by
  have hlo : (asRat (lowerEndpoint left) : ℝ) ≤ (gammaBound sqrtPiLower n : ℝ) := by exact_mod_cast hl.2.2.1
  have hhi : (gammaBound sqrtPiUpper (n + 1) : ℝ) ≤ (asRat (upperEndpoint right) : ℝ) := by exact_mod_cast hr.2.2.2
  have hstart : (2 : ℝ) ≤ n / 2 := by
    apply (le_div_iff₀ (by norm_num : (0 : ℝ) < 2)).mpr
    norm_num
    exact_mod_cast hn
  have hmid := hstart.trans hx.1
  have hstop := hmid.trans hx.2
  have mono := Real.Gamma_strictMonoOn_Ici.monotoneOn
  exact ⟨hlo.trans ((gamma_bounds n (by lia)).1.trans (mono hstart hmid hx.1)),
    (mono hmid hstop hx.2).trans ((gamma_bounds (n + 1) (by lia)).2.trans hhi)⟩

def WithinTolerance (n : ℕ) (v : Binary64) : Prop :=
  v.isFinite = true ∧ (Binary64.zero false).less v = true ∧
    (1 - relativeTolerance n) * gammaBound sqrtPiUpper n ≤ asRat v ∧
    asRat v ≤ (1 + relativeTolerance n) * gammaBound sqrtPiLower n

instance (n : ℕ) (v : Binary64) : Decidable (WithinTolerance n v) :=
  inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _))

theorem relative_error {n : ℕ} (hn : 0 < n) {v : Binary64} (h : WithinTolerance n v) :
    |(asRat v : ℝ) - Real.Gamma (n / 2)| ≤ (relativeTolerance n : ℝ) * Real.Gamma (n / 2) := by
  have positive : 0 < Real.Gamma ((n : ℝ) / 2) := Real.Gamma_pos_of_pos (by positivity)
  have tolerance : (relativeTolerance n : ℝ) ∈ Set.Icc 0 1 := by
    unfold relativeTolerance
    split_ifs <;> norm_num [Set.mem_Icc]
  obtain ⟨lower, upper⟩ := gamma_bounds n hn
  have certified := Numerical.RelativeError.of_enclosure positive.le lower upper tolerance
    (by exact_mod_cast h.2.2.1 : (1 - (relativeTolerance n : ℝ)) * (gammaBound sqrtPiUpper n : ℝ) ≤ (asRat v : ℝ))
    (by exact_mod_cast h.2.2.2 : (asRat v : ℝ) ≤ (1 + (relativeTolerance n : ℝ)) * (gammaBound sqrtPiLower n : ℝ))
  simpa only [Numerical.RelativeError, abs_of_pos positive] using certified

private theorem all_nodes : ∀ i : Fin 32,
    let n := i.val + 1
    let v := spougeHalf n
    WithinTolerance n v ∧ EnclosesNode n v ∧
      ((halfArgument n).add (.ofBits 0x4022000000000000)).less (.zero false) = false := by
  decide +kernel

theorem checked_node {n : Int} (lower : 1 ≤ n) (upper : n ≤ 32) :
    WithinTolerance n.toNat (spougeHalf n) ∧ EnclosesNode n.toNat (spougeHalf n) ∧
      ((halfArgument n).add (.ofBits 0x4022000000000000)).less (.zero false) = false := by
  have node := all_nodes ⟨n.toNat - 1, by lia⟩
  simpa only [show n.toNat - 1 + 1 = n.toNat by lia, Int.toNat_of_nonneg (by lia : 0 ≤ n)] using node

private theorem gamma_defined {x : ℝ} (h : 0 < x) (m : ℕ) : x ≠ -(m : ℝ) := by
  linarith [Nat.cast_nonneg (α := ℝ) m]

theorem half_contract {n : Int} (lower : 1 ≤ n) (upper : n ≤ 32) :
    spouge_gamma_half.ensures n (spougeHalf n) := by
  have checked := (checked_node lower upper).1
  have bound := relative_error (by lia : 0 < n.toNat) checked
  have argument : 0 < (n : ℝ) / 2 := by positivity
  have cast_n : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg (by lia : 0 ≤ n)
  have tolerance : (relativeTolerance n.toNat : ℝ) =
      (Specs.gamma_error_units n : ℝ) / 10^14 := by
    unfold relativeTolerance Specs.gamma_error_units
    split_ifs <;> norm_num <;> lia
  rw [tolerance, cast_n] at bound
  refine ⟨checked.1, checked.2.1, ?_⟩
  norm_num [Contract.present, checked.1, gamma_defined argument] at bound ⊢
  linarith only [bound]

theorem interval_contract {n : Int} (lower : 4 ≤ n) (upper : n ≤ 31) :
    spouge_gamma_interval.ensures n (lowerEndpoint (spougeHalf n), upperEndpoint (spougeHalf (n + 1))) := by
  have left := (checked_node (by lia : 1 ≤ n) (by lia : n ≤ 32)).2.1
  have right := (checked_node (by lia : 1 ≤ n + 1) (by lia : n + 1 ≤ 32)).2.1
  have cast_n : (n.toNat : ℝ) = n := by exact_mod_cast Int.toNat_of_nonneg (by lia : 0 ≤ n)
  have inside {x : ℝ} (hl : (n : ℝ) / 2 ≤ x) (hu : x ≤ ((n : ℝ) + 1) / 2) :
      (asRat (lowerEndpoint (spougeHalf n)) : ℝ) ≤ Real.Gamma x ∧
      Real.Gamma x ≤ (asRat (upperEndpoint (spougeHalf (n + 1))) : ℝ) := by
    apply encloses_between (n := n.toNat) (by lia) left
    · simpa only [show n.toNat + 1 = (n + 1).toNat by lia] using right
    · simpa [Set.mem_Icc, cast_n] using And.intro hl hu
  have arg_lower : (4 : ℝ) ≤ n := by exact_mod_cast lower
  have defined {x : ℝ} (hl : (n : ℝ) / 2 ≤ x) : ∀ m : ℕ, x ≠ -(m : ℝ) :=
    gamma_defined (by linarith)
  refine ⟨left.1, right.2.1, ?_⟩
  set_option backward.isDefEq.respectTransparency.types false in
  simp [Contract.Expr.denote, Contract.IntOp.apply, Contract.Outcome.Holds, Contract.Outcome.bind, Contract.Outcome.pure,
    Contract.Outcome.checked, Contract.Outcome.branch, Contract.Outcome.quantify, Set.mem_Icc, left.1,
    right.2.1, and_imp]
  constructor
  · intro x hl _
    exact ⟨defined hl, fun _ _ => defined hl⟩
  · intro x hl hu
    have bounds := inside hl hu
    simp [defined hl, bounds.1, bounds.2]

end SpougeGamma
