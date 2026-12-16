/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.FpFieldArithmetic
import Vjl.Proof.Logic.Verify
import NumberTheory.ReducedResidues
open Vjl Vjl.Logic Vjl.ReducedResidues
namespace FpFieldArithmetic

vjl_program
theorem verified : Claims := by
  vjl_verify grind
  case «fp_neg.entry.post(res).4» => simp_all [Obl]
  case «fp_neg.entry.post(_,_).2» | «fp_neg.entry.post(_,_).4» =>
    have nonnegative : 0 ≤ x.fst := (‹IntTy.u64.InRange x.fst›).1
    have upper := (‹IntTy.u64.InRange x.snd.fst.fst›).2
    have below : x.fst < x.snd.fst.fst := pre
    have wrapped : IntTy.u64.wrap (x.snd.fst.fst - x.fst) = x.snd.fst.fst - x.fst :=
      IntTy.wrap_eq_self ⟨by lia, by lia⟩
    simp_all [Obl, negated_residue _ _ nonnegative below] <;> lia
  case «fp_neg.Satisfiable» =>
    refine ⟨_, [], (0, 1, 0), rfl, ?_⟩
    vjl_witness
  case «fp_eq.Satisfiable» =>
    refine ⟨_, [], (0, 1, 0), (0, 1, 0), rfl, ?_⟩
    vjl_witness
  case «lib_AbstractAlgebra_check_parent__fpFieldElem__fpFieldElem.Realizable» =>
    rintro _ heap ⟨x, y, rfl, valid_x, valid_y, _⟩
    exact ⟨_, heap, x, y, true, rfl, valid_x, valid_y, rfl, trivial, Frame.refl .., rfl⟩
  case «lib_deepcopy__fpFieldElem.Realizable» =>
    rintro _ heap ⟨x, rfl, valid, _⟩
    exact ⟨_, heap, x, x, rfl, valid, rfl, valid, Frame.refl .., rfl, rfl⟩
end FpFieldArithmetic
