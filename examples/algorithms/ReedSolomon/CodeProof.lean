/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.Program
import ReedSolomon.CodeMath

open Polynomial Vjl Vjl.Logic

namespace ReedSolomon

theorem rs_eval.proof : rs_eval.Obligations := by
  vjl_auto2
  case «rs_eval.entry.inv.loop1.suffix» => simp [Obl]; rfl
  case «rs_eval.loop1.inv.loop1.suffix» =>
    subst res
    rw [fieldMul (by assumption) (by assumption), fieldXor, ofInt_toInt, suffix, ofInt_toInt,
      eval_drop_step word (by lia) upper]
  case «rs_eval.loop1.post(value)» =>
    have iz : i = 0 := by lia
    simpa [iz] using suffix

private theorem alpha_step {j point : Int} (lo : 0 ≤ j) (p : point = toInt (alpha ^ j.toNat)) :
    Specs.rs_field_mul point 2 = toInt (alpha ^ (j+1).toNat) := by
  subst point
  rw [fieldMul (toInt_fits _) (by decide), ofInt_toInt, ofInt_two,
    show (j+1).toNat = j.toNat + 1 by lia, pow_succ]

theorem rs_syndromes.proof : rs_syndromes.Obligations := by
  vjl_auto2
  case «rs_syndromes.entry.inv.loop1.point_eq» => simp [Obl]; rfl
  case «rs_syndromes.loop1.inv.loop1.point_eq» =>
    subst_vars
    exact alpha_step lower rfl
  case «rs_syndromes.loop1.inv.loop1.evaluated» =>
    intro l hl
    subst_vars
    rw [iset_add_one, bytePolynomial_set (by lia)]
    split
    · rename_i eq
      rw [eq, alpha_step lower rfl, ofInt_toInt, ofInt_toInt]
      congr 2
      lia
    · exact evaluated l (by lia)
  case «rs_syndromes.loop1.post(syndromes).value» =>
    exact fun l hl => evaluated l (by lia)

end ReedSolomon
