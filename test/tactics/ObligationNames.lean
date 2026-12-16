/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage

open Vjl Vjl.Logic

namespace ObligationNames

example (a b : Int) (h : a = b) : True ∧ Contract.present (b = a) (a = b) eq_comm := by
  run_tac
    let target ← Lean.Elab.Tactic.getMainTarget
    let shown := (← Lean.Meta.ppExpr target).pretty
    unless shown == "True ∧ a = b" do throwError "contract display: {shown}"
  exact ⟨trivial, h⟩

structure Window (n : Int) : Prop where
  lower : 0 ≤ n
  upper : n < IntTy.i64.max

example (n : Int) (window : Window n) : Obl .inv "scan.loop1.inv@L13" (Window n) := by
  vjl_unfold
  case «scan.loop1.inv.lower» =>
    guard_target =ₛ Obl .inv "scan.loop1.inv@L13.lower" (0 ≤ n)
    assumption
  case «scan.loop1.inv.upper» =>
    guard_target =ₛ Obl .inv "scan.loop1.inv@L13.upper" (n < IntTy.i64.max)
    assumption

example (x : Int) (valid : x ≤ 2^32) : Obl .post "word.entry.post@L24" (x ≤ 2^32 ∧ x = x) := by
  refine ?«word.entry.post.2»
  vjl_unfold
  case «word.entry.post.2.1» =>
    guard_target =ₛ Obl .post "word.entry.post@L24.1" (x ≤ 2^32)
    exact valid
  case «word.entry.post.2.2» =>
    guard_target =ₛ Obl .post "word.entry.post@L24.2" (x = x)
    rfl

end ObligationNames
