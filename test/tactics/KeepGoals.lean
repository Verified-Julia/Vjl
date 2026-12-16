/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.KeepGoals
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace KeepGoals

def tri : Nat → Int
  | 0 => 0
  | k + 1 => tri k + (k + 1)

structure Inv (n i s : Int) : Prop where
  lo : 1 ≤ i
  hi : i ≤ n + 1
  pos : 0 ≤ s
  small : s ≤ 1000 * i
  sum : s = tri (i - 1).toNat

vjl_spec tri

vjl_loop tri.loop1
  invariant Inv n i s
  decreasing n + 1 - i

vjl_program

theorem step (i s : Int) (h : 1 ≤ i) (hs : s = tri (i - 1).toNat) : s + i = tri (i + 1 - 1).toNat := by
  rw [hs, show (i + 1 - 1).toNat = (i - 1).toNat + 1 by lia, tri]
  lia

/--
trace: n : Int
n_range : IntTy.i64.InRange n
pre : tri.requires n
i s : Int
i_range : IntTy.i64.InRange i
s_range : IntTy.i64.InRange s
inv : Inv n i s
a✝ : i ≤ n
⊢ Obl Kind.inv "tri.loop1.inv.loop1" (Inv n (i + 1) (s + i))
-/
#guard_msgs in
theorem by_vc : tri.Obligations := by
  vjl_vc
  case «tri.entry.inv.loop1» => exact ⟨by lia, by have := pre.1; lia, by lia, by lia, rfl⟩
  case «tri.loop1.inv.loop1» =>
    trace_state
    obtain ⟨lo, hi, pos, small, sum⟩ := inv
    have bound : n ≤ 1000 := pre.2
    exact ⟨by lia, by lia, by lia, by lia, step i s lo sum⟩
  all_goals vjl_close2

/--
trace: n : Int
n_range : IntTy.i64.InRange n
pre : tri.requires n
i s : Int
i_range : IntTy.i64.InRange i
s_range : IntTy.i64.InRange s
inv : Inv n i s
a✝ : i ≤ n
⊢ Obl Kind.inv "tri.loop1.inv.loop1" (Inv n (i + 1) (s + i))
-/
#guard_msgs in
theorem by_auto : tri.Obligations := by
  vjl_auto2 keep
  case «tri.entry.inv.loop1» => exact ⟨by lia, by have := pre.1; lia, by lia, by lia, rfl⟩
  case «tri.loop1.inv.loop1» =>
    trace_state
    obtain ⟨lo, hi, pos, small, sum⟩ := inv
    have bound : n ≤ 1000 := pre.2
    exact ⟨by lia, by lia, by lia, by lia, step i s lo sum⟩

theorem by_split : tri.Obligations := by
  vjl_auto2
  case «tri.entry.inv.loop1.sum» => rfl
  case «tri.loop1.inv.loop1.sum» => exact step i s lo sum

#guard_msgs (drop info) in
#check @by_split.vjl.«tri.entry.inv.loop1.lo»

#guard_msgs (drop info) in
#check @by_vc.vjl.«tri.loop1.inv.loop1»

/-- warning: vjl: the automation closed «tri.entry.inv.loop1.lo»; remove this case -/
#guard_msgs in
theorem stale : tri.Obligations := by
  vjl_auto2
  case «tri.entry.inv.loop1.lo» => lia
  case «tri.entry.inv.loop1.sum» => rfl
  case «tri.loop1.inv.loop1.sum» => exact step i s lo sum

theorem typo : tri.Obligations := by
  vjl_auto2
  fail_if_success case «tri.loop1.inv.loop9» => trivial
  case «tri.entry.inv.loop1.sum» => rfl
  case «tri.loop1.inv.loop1.sum» => exact step i s lo sum

open Lean Meta Elab Tactic in
example : True := by
  run_tac do
    let g ← mkFreshExprSyntheticOpaqueMVar (Stage.mkObl (mkConst ``Kind.post) "demo.post" (← mkEq (toExpr 1) (toExpr 2)))
    match ← Stage.asTheorem `demo.vjl g.mvarId! (← mkEqRefl (toExpr 1)) with
    | .ok _ => throwError "the kernel accepted an ill-typed proof"
    | .error msg =>
      unless (← msg.toString).startsWith "vjl: the kernel rejects the proof of demo.post" do
        throwError "unexpected message {msg}"
  trivial

open Lean Meta Elab Tactic in
example : True := by
  run_tac do
    if ← Stage.boundedBy 1000000 (throwMaxRecDepthAt .missing) then throwError "boundedBy closed a failed attempt"
    let goals (tac : TSyntax `tactic) : TacticM (Nat × List String) := do
      let log ← Core.getMessageLog
      Core.resetMessageLog
      let g ← mkFreshExprSyntheticOpaqueMVar (mkConst ``tri.Obligations)
      let n := (← Tactic.run g.mvarId! (evalTactic tac)).length
      let said ← (← Core.getMessageLog).toList.mapM (·.data.toString)
      Core.setMessageLog log
      return (n, said.filter (·.startsWith "vjl_auto2"))
    let says (outcome m : String) : Bool := m.startsWith "vjl_auto2 left «tri." && (m.splitOn outcome).length == 2
    let (all, _) ← goals (← `(tactic| vjl_vc))
    let saved ← Stage.presenter.get
    Stage.presenter.set fun _ _ _ => throwMaxRecDepthAt .missing
    try
      let (kept, said) ← goals (← `(tactic| vjl_auto2 keep))
      unless kept == all && said.length == all && said.all (says "» open, because the automation failed:") do
        throwError "vjl_auto2 keep left {kept} of the {all} goals of vjl_vc, and warned {said}"
      let (split, said) ← goals (← `(tactic| vjl_auto2))
      unless split ≤ all && said.length == all &&
          said.all (says "» whole, so its parts have no `case` tags, because the automation failed:") do
        throwError "vjl_auto2 left {split} of the {all} goals of vjl_vc, and warned {said}"
    finally
      Stage.presenter.set saved
  trivial

end KeepGoals
