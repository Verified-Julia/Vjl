/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Ghost
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Ghost

vjl_spec advance ghost (lo : Int)
  requires lo = i ∧ 0 ≤ lo ∧ lo ≤ n ∧ n ≤ 100
  ensures result = n ∧ lo ≤ result

vjl_loop advance.loop1
  invariant lo ≤ i_2 ∧ i_2 ≤ n
  decreasing n - i_2

vjl_spec useadvance

vjl_program

/--
info: case «advance.entry.inv.loop1»
i n : Int
i_range : IntTy.i64.InRange i
n_range : IntTy.i64.InRange n
lo : Int
pre₁ : lo = i
pre₂ : 0 ≤ lo
pre₃ : lo ≤ n
pre₄ : n ≤ 100
⊢ Obl Kind.inv "advance.entry.inv.loop1" (∀ (lo : Int), lo = i ∧ 0 ≤ lo ∧ lo ≤ n ∧ n ≤ 100 → lo ≤ i ∧ i ≤ n)
-/
#guard_msgs in
#vjl_vc advance.entry.Obligations

theorem verified : Claims := by
  vjl_verify
  case «useadvance.entry.pre.advance» => exact ⟨0, rfl, Int.le_refl 0, pre₁, pre₂⟩
  case «useadvance.entry.post(res)» => exact (advance_post 0 ⟨rfl, Int.le_refl 0, pre₁, pre₂⟩).1
  case «advance.loop1.inv.loop1» =>
    intro lo' h
    have := inv lo' h
    exact ⟨by lia, by lia⟩
  all_goals (intro lo' h; have := inv lo' h; exact ⟨by lia, by lia⟩)

end Ghost
