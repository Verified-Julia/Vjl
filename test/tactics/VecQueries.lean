/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.VecQueries
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace VecQueries

vjl_spec query_size
vjl_spec query_indices
vjl_spec query_first
vjl_spec query_last
vjl_spec query_nested_first
vjl_spec query_nested_last
vjl_spec query_sum
vjl_spec query_unsigned_sum
vjl_spec query_big_sum
vjl_spec query_maximum
vjl_spec query_minimum
vjl_spec query_in
vjl_spec query_equal
vjl_spec query_reverse
vjl_spec query_reverse!
vjl_spec query_clear
vjl_spec query_nested_reverse
vjl_spec query_nested_clear
vjl_spec query_bool_equal
vjl_spec query_range_length
vjl_spec query_shift
vjl_spec query_unshift
vjl_spec query_string_length
vjl_spec query_string_concat

vjl_program

/--
info: case «query_maximum.entry.bounds(v)».«query_maximum.entry.bounds»
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
pre : query_maximum.requires v
⊢ Obl Kind.bounds "query_maximum.entry.bounds(v)@L58" (v ≠ [])
case «query_maximum.entry.post(maximum)».«query_maximum.entry.post»
v : List Int
v_elems : ∀ (x : Int), x ∈ v → IntTy.i64.InRange x
v_len : IntTy.i64.InRange ↑v.length
pre : query_maximum.requires v
maximum : Int
maximum_mem : maximum ∈ v
maximum_bound : ∀ (y : Int), y ∈ v → y ≤ maximum
⊢ Obl Kind.post "query_maximum.entry.post(maximum)" (query_maximum.ensures v maximum)
-/
#guard_msgs in
#vjl_vc query_maximum.entry.Obligations

theorem verified : Claims := by
  vjl_verify
  case «query_unsigned_sum.entry.post(v)» => exact IntTy.wrap_sum_unsigned v_elems rfl pre
  case «query_maximum.entry.post(maximum).2» =>
    intro i hi
    rw [mem_irange] at hi
    exact maximum_bound _ (idx_mem hi.1 hi.2)
  case «query_minimum.entry.post(minimum).2» =>
    intro i hi
    rw [mem_irange] at hi
    exact minimum_bound _ (idx_mem hi.1 hi.2)
  case «query_reverse.entry.post(v).3» =>
    show v.reverse⟦1⟧ = v⟦v.length⟧
    rw [idx_reverse (Int.le_refl 1) (by simpa using pre), Int.add_sub_cancel]
  case «query_reverse!.entry.post().2» =>
    intro i hi
    simp only [List.length_reverse, mem_irange] at hi ⊢
    exact idx_reverse hi.1 hi.2
  case «query_nested_reverse.entry.overflow.add(k)» =>
    simp [idx]
    constructor <;> simp [IntTy.min, IntTy.max] <;> lia
  case «query_nested_reverse.entry.overflow.sub(k)» =>
    simp [idx]
    constructor <;> simp [IntTy.min, IntTy.max] <;> lia
  case «query_nested_reverse.entry.post.sub(k)» =>
    simp [idx]
    lia
  case «query_unshift.entry.post.div(x,n).1» => exact Int.ediv_nonneg pre₂ (Int.pow_nonneg (by decide))
  case «query_unshift.entry.post.div(x,n).2» => exact Int.ediv_le_self _ pre₂
  case «query_bool_equal.entry.post(x,y)» => cases x <;> cases y <;> decide
  case «query_string_concat.entry.post(s)» => exact of_decide_eq_true (by simp)

end VecQueries
