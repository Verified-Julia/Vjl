/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Invariants

open Vjl Vjl.Logic Orbmod2.Seen

namespace Orbmod2.Algorithm

set_option hygiene false in
macro "orb_mark_vcs" : tactic => `(tactic|
  (vjl_auto2
   all_goals
     subst chunk_shift
     subst chunk_mask
     have xlo : 0 ≤ x := (show IntTy.u64.InRange x from ‹_›).1
     have hi : x < 64 * seen.length := by assumption
     have words : Words seen := by assumption
     have lenhi := (show IntTy.i64.InRange (seen.length : Int) from ‹_›).2
     have imin : IntTy.i64.min ≤ 0 := by decide
     have idx : IntTy.i64.InRange (x / 64) := ⟨by lia, by lia⟩
     have successor : IntTy.i64.InRange (x / 64 + 1) := ⟨by lia, by lia⟩
     simp (disch := assumption) only [Obl, chunk_index, one_mask, store_insert] at *
   all_goals first
     | assumption
     | contradiction
     | exact ⟨by lia, by lia⟩
     | (have visited := (masked_nonzero words xlo hi).mp ‹_›
        first
          | exact ⟨defined xlo hi, by simp [absent words xlo hi, visited]⟩
          | apply observation words words xlo rfl
            intro z
            by_cases h : z = x.toNat <;> simp [h, visited])
     | (have clear : ¬marked seen x.toNat = true := fun h =>
          absurd ((masked_nonzero words xlo hi).mpr h) (by assumption)
        exact ⟨defined xlo hi, by simp [absent words xlo hi, clear]⟩)
     | (have fits : x.toNat / 64 < seen.length := by lia
        exact observation words (inserted_words words _ fits) xlo (length_insert ..) (marked_insert fits))))

theorem _is_new_mod2!.proof : _is_new_mod2!.Obligations := by orb_mark_vcs

theorem _is_new_mod2!.Satisfiable.proof : _is_new_mod2!.Satisfiable := by
  exact ⟨_, oneHeap, 0, 0, [1], 6, 63, rfl, (by decide : IntTy.u64.InRange 0), oneHeap_view,
    (by decide : IntTy.i64.InRange 6), (by decide : IntTy.u64.InRange 63),
    rfl, rfl, by decide⟩

end Orbmod2.Algorithm
