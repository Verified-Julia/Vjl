/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.SchreierSims
import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic

set_option Elab.async false

namespace SchreierSims

def comp (a b : List Int) : List Int := b.map fun x => a⟦x⟧

theorem idx_succ (xs : List Int) (n : Nat) : xs⟦(n : Int) + 1⟧ = xs.getD n 0 := by simp [idx]

theorem length_comp (a b : List Int) : (comp a b).length = b.length := by simp [comp]

theorem idx_comp {a b : List Int} {k : Int} (h1 : 1 ≤ k) (h2 : k ≤ b.length) :
    (comp a b)⟦k⟧ = a⟦b⟦k⟧⟧ := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, k = (n : Int) + 1 := ⟨(k - 1).toNat, by lia⟩
  rw [idx_succ, idx_succ, comp, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_map, List.getElem?_eq_getElem (by lia)]
  rfl

theorem ext_idx {xs ys : List Int} (hl : xs.length = ys.length)
    (h : ∀ k ∈ irange 1 xs.length, xs⟦k⟧ = ys⟦k⟧) : xs = ys := by
  apply List.ext_getElem hl
  intro n h1 h2
  have := h (n + 1) (mem_irange.mpr ⟨by lia, by lia⟩)
  rwa [idx_succ, idx_succ, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
    List.getElem?_eq_getElem h1, List.getElem?_eq_getElem h2] at this

structure CompLoop (left right : List Int) (i n : Int) (result : List Int) : Prop where
  len_n : n = right.length
  lo : 0 ≤ i
  hi : i ≤ n
  len : result.length = right.length
  done : ∀ k ∈ irange 1 i, result⟦k⟧ = left⟦right⟦k⟧⟧

vjl_spec compose_tables returns fresh
  requires ∀ k ∈ irange 1 right.length, 1 ≤ right⟦k⟧ ∧ right⟦k⟧ ≤ left.length
  ensures result = comp left right

vjl_loop compose_tables.loop1
  invariant CompLoop left right i n result
  decreasing n - i

vjl_program

set_option profiler true in
theorem compose_tables_vc : VC prog tannot.toAnnot 4 compose_tables.tspec.toFnSpec := by
  vjl_auto2
  case «compose_tables.loop1.post(result)» =>
    refine ext_idx (by rw [len, length_comp]) fun k hk => ?_
    rw [mem_irange] at hk
    rw [idx_comp hk.1 (by lia)]
    exact done k (mem_irange.mpr ⟨hk.1, by lia⟩)

end SchreierSims
