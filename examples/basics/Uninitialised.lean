/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Uninitialised
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace Uninitialised

structure Filled {α : Type} [Inhabited α] (P : Int → α → Prop) (n i : Int) (v : List α) : Prop where
  low : 1 ≤ i
  high : i ≤ n + 1
  size : (v.length : Int) = n
  done : ∀ k, 1 ≤ k → k < i → P k v⟦k⟧

vjl_spec sensor_table
vjl_loop sensor_table.loop1
  invariant Filled (fun k (r : Int × Binary64 × Unit) => r.1 = k) n i v
  decreasing (n + 1 - i).toNat

vjl_spec pair_table
vjl_loop pair_table.loop1
  invariant Filled (fun k (r : Int × Int × Unit) => r.1 = k ∧ r.2.1 = 2 * k) n i v
  decreasing (n + 1 - i).toNat

vjl_program

theorem verified : Claims := by
  vjl_verify
  case «sensor_table.loop1.post(v).2» =>
    intro k hk
    obtain ⟨lo, hi⟩ := mem_irange.mp hk
    have hl : k ≤ (v.length : Int) := by lia
    simp only [List.length_map, idx_map _ lo hl]
    exact done k lo (by lia)
  case «pair_table.loop1.inv.loop1.done» =>
    intro k lo hi
    rw [idx_iset (by lia) (by lia) lo]
    split
    · subst_vars
      exact ⟨rfl, rfl⟩
    · exact done k lo (by lia)
  case «pair_table.loop1.post(v).2» =>
    intro k hk
    obtain ⟨lo, hi⟩ := mem_irange.mp hk
    have hl : k ≤ (v.length : Int) := by lia
    simp only [List.length_map, idx_map _ lo hl]
    exact ⟨(done k lo (by lia)).1, (done k lo (by lia)).2⟩

end Uninitialised
