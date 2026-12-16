/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Tournament.standings
import Vjl.Proof.Logic.Verify
import Combinat.Laws

open Vjl Vjl.Logic Combinat.Laws

namespace Tournament.standings

vjl_program

theorem verified : Claims := by
  vjl_verify
  case «total_games.loop1.overflow.add(t,res)» | «total_games.loop1.post.add(t,res)» |
      «total_games.loop1.inv.loop1.6» | «total_games.loop1.inv.loop1.7» =>
    have hk := pre₁ k (mem_irange.mpr ⟨by lia, by lia⟩)
    have hg := pairs_range teams⟦k⟧ hk.1 hk.2
    rw [← lib_games__i64_post] at hg
    simp only [Obl, IntTy.InRange, IntTy.min, IntTy.max] at *
    lia

end Tournament.standings
