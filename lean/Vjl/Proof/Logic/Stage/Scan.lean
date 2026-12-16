/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage

open Lean Elab Tactic Parser.Tactic

namespace Vjl.Logic

structure Scan (xs : List α) (i : Int) (property : List α → Prop) : Prop where
  lo : 0 ≤ i
  hi : i ≤ xs.length
  value : property (xs.take i.toNat)

theorem Scan.finished {xs : List α} {i : Int} (done : ¬ i < xs.length) :
    xs.take i.toNat = xs := List.take_of_length_le (by lia)

private theorem Scan.filterRoom {xs : List α} {i cap : Int} {keep : α → Bool}
    (step : i < xs.length) (capBound : (xs.length : Int) ≤ cap) (lo : 0 ≤ i) :
    (((xs.take i.toNat).filter keep).length : Int) < cap := by
  have filtered := List.length_filter_le keep (xs.take i.toNat)
  have taken := List.length_take_le i.toNat xs
  lia

syntax "vjl_scan_loop " ident (&" fresh" (ppSpace ident)+)? " over " ident " at " ident " invariant " term : command
macro_rules
  | `(vjl_scan_loop $loop $[fresh $objs*]? over $xs at $i invariant $pred) =>
    `(vjl_loop $loop $[fresh $objs*]? invariant Scan $xs $i $pred decreasing (($xs).length : Int) - $i)

syntax (name := scanTac) "vjl_scan" (" [" simpLemma,* "]")? : tactic

@[tactic scanTac] def evalScan : Tactic := fun stx => do
  let lemmas := (Stage.lemmaArgs stx[1]).map fun s => (⟨s⟩ : TSyntax ``simpLemma)
  let step ← `(tactic| first
    | rfl
    | with_reducible apply Vjl.forall_idx <;> assumption
    | subst_vars; apply Scan.filterRoom <;> assumption
    | subst_vars
      try simp (disch := assumption) only [Scan.finished, take_succ_idx, Bool.decide_eq_true] at *
      all_goals try simp [*, Obl, List.sum_append, List.foldl_append, List.any_append, $[$lemmas:simpLemma],*]
      all_goals first
        | lia
        | grind only [idx_mem, List.length_filter_le, List.length_take_le, IntTy.InRange])
  let leaves ← Tactic.run (← getMainGoal) (evalTactic (← `(tactic| vjl_auto2)))
  replaceMainGoal (← leaves.filterM fun g => do return !(← Stage.closesWith g step))

end Vjl.Logic
