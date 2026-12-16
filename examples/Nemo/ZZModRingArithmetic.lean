/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ZZModRingArithmetic
import Vjl.Proof.Logic.Verify
import Nemo.ZZRingElemComparison
import NumberTheory.ReducedResidues
open Vjl Vjl.Logic Vjl.ReducedResidues
namespace ZZModRingArithmetic

vjl_program
theorem verified : Claims := by
  vjl_verify grind
  case «zzmod_neg.entry.post(res).4» | «zzmod_neg.entry.post(res,_).4» =>
    simp_all [Obl] <;>
      (rw [negated_residue _ _ (by lia) (by lia)]
       split <;> lia)
  case «zzmod_add.entry.post(res,_).4» | «zzmod_add.entry.post(res,_).2.4» =>
    simp_all [Obl] <;>
      (rw [added_residues _ _ _ (by lia) (by lia) (by lia) (by lia)]
       split <;> lia)
  case «zzmod_sub.entry.post(res,_).4» | «zzmod_sub.entry.post(res,_).2.4» =>
    simp_all [Obl] <;>
      (rw [subtracted_residues _ _ _ (by lia) (by lia) (by lia) (by lia)]
       split <;> lia)
  case «zzmod_neg.Satisfiable» =>
    refine ⟨_, [], (0, 1, 0), rfl, ?_⟩
    vjl_witness
  case «zzmod_add.Satisfiable» | «zzmod_sub.Satisfiable» | «zzmod_eq.Satisfiable» =>
    refine ⟨_, [], (0, 1, 0), (0, 1, 0), rfl, ?_⟩
    vjl_witness
  case «lib_cmp__ZZRingElem__ZZRingElem.Realizable» | «lib_cmp__ZZRingElem__i64.Realizable» |
      «lib_cmp__ZZRingElem__u64.Realizable» => zz_cmp_realizable
  case «lib_AbstractAlgebra_check_parent__ZZModRingElem__ZZModRingElem.Realizable» =>
    rintro _ heap ⟨x, y, rfl, valid_x, valid_y, _⟩
    exact ⟨_, heap, x, y, true, rfl, valid_x, valid_y, rfl, trivial, Frame.refl .., rfl⟩
  case «lib_deepcopy__ZZModRingElem.Realizable» =>
    rintro _ heap ⟨x, rfl, valid, _⟩
    exact ⟨_, heap, x, x, rfl, valid, rfl, valid, Frame.refl .., rfl, rfl⟩
end ZZModRingArithmetic
