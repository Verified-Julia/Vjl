/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import SchreierSims.Refinement

open Vjl Vjl.Logic SSMath

namespace SchreierSims

theorem compose_tables.proof : compose_tables.Obligations := by
  vjl_auto2 [comp_of]

theorem invert_table.proof : invert_table.Obligations := by
  vjl_auto2 [isP_rng', inv_of]
  case «invert_table.loop1.inv.loop1.done» => exact inv_step perm len done lo (by vjl_lia)

theorem sift_insert.entry.proof : sift_insert.entry.Obligations := by
  vjl_auto2 [row_zero, isP_len']

theorem sift_insert.loop1.proof : sift_insert.loop1.Obligations := by
  vjl_auto2 [row_succ, row_nonneg, row_le, isP_len', isP_rng', perms_at, isP_len', isP_self, isP_inv', isP_comp]
  case «sift_insert.loop1.post(true).1» =>
    subst_vars; rw [insertT_some (sift.trans (sift_found lo))]
  case «sift_insert.loop1.post(true).2» =>
    subst_vars; rw [sift, sift_found lo]; rfl
  case «sift_insert.loop1.inv.loop1.sift» =>
    subst_vars; rw [sift, sift_next perm hP lo]
  case «sift_insert.loop1.inv.loop1.2.sift» =>
    rw [sift, sift_skip lo]
  case «sift_insert.loop1.post(false).1» =>
    subst_vars; rw [insertT_none (sift.trans (sift_done (by vjl_lia)))]
  case «sift_insert.loop1.post(false).2» =>
    subst_vars; rw [sift, sift_done (by vjl_lia)]; rfl

theorem sims_table.entry.proof : sims_table.entry.Obligations := by
  vjl_auto2 [row_zero]

theorem sims_table.loop1.proof : sims_table.loop1.Obligations := by
  vjl_auto2 [row_succ, row_full, row_nonneg, good_init', cov_nil]

theorem sims_table.loop2.proof : sims_table.loop2.Obligations := by
  vjl_auto2 [row_pred, row_nonneg, row_le, row_le', replicate_snoc']
  case «sims_table.loop2.overflow(table)» =>
    have endRow := row_le' (by vjl_lia : 0 ≤ i) ihi
    change (table.length : Int) < tableCapacity
    vjl_lia
  case «sims_table.loop2.overflow.add(size)» =>
    have endRow := row_le' (by vjl_lia : 0 ≤ i) ihi
    have max := (by decide : tableCapacity ≤ IntTy.i64.max)
    have min := (by decide : IntTy.i64.min ≤ 0)
    constructor <;> vjl_lia

theorem sims_table.loop3.proof : sims_table.loop3.Obligations := by
  vjl_auto2 [good_len', good_perms, isP_of_raw, good_gen, cov_gen, cov_full]

theorem sims_table.loop4.proof : sims_table.loop4.Obligations := by
  vjl_auto2 [good_len', closed_zero]

theorem sims_table.loop5.proof : sims_table.loop5.Obligations := by
  vjl_auto2 [good_len', closed_skip, complete_of', row_zero']

theorem sims_table.loop6.proof : sims_table.loop6.Obligations := by
  vjl_auto2 [good_len', good_at, good_perms, isP_len', isP_rng', isP_comp, good_pair, cov_ins, keeps, empties_lt,
    row_step, row_skip, closed_row]

theorem schreier_sims.proof : schreier_sims.Obligations := by
  vjl_auto2 [entries_nil, entries_snoc, entries_skip, good_len', entries_len']
  case «schreier_sims.loop1.post(strong).1» =>
    subst_vars; rw [show c.toNat = table.length by vjl_lia, List.take_length]; exact (ss_post n0 gens good cov).1
  case «schreier_sims.loop1.post(strong).3» =>
    subst_vars; rw [show c.toNat = table.length by vjl_lia, List.take_length]; exact (ss_post n0 gens good cov).2.2

theorem contains.entry.proof : contains.entry.Obligations := by
  vjl_auto2 [row_zero, isP_of_raw, isP_len']

theorem contains.loop1.proof : contains.loop1.Obligations := by
  vjl_auto2 [row_succ, row_nonneg, row_le, good_len', isP_of_raw, isP_len', isP_rng', good_at, good_perms, isP_len',
    isP_self, isP_inv', isP_comp]
  case «contains.loop1.post(false).1» =>
    subst_vars; exact (co_post n0 gens gP good cov complete false (by rw [sift, sift_found lo]; simp)).1
  case «contains.loop1.post(false).2» =>
    subst_vars; exact (co_post n0 gens gP good cov complete false (by rw [sift, sift_found lo]; simp)).2
  case «contains.loop1.inv.loop1.sift» =>
    subst_vars; rw [sift, sift_next (good_perms good n0) hP lo]
  case «contains.loop1.inv.loop1.2.sift» =>
    rw [sift, sift_skip lo]
  case «contains.loop1.post(true).1» =>
    exact (co_post n0 gens gP good cov complete true (iff_of_true rfl (sift.trans (sift_done (by vjl_lia))))).1
  case «contains.loop1.post(true).2» =>
    exact (co_post n0 gens gP good cov complete true (iff_of_true rfl (sift.trans (sift_done (by vjl_lia))))).2

theorem group_order.entry.proof : group_order.entry.Obligations := by
  vjl_auto2 [row_zero, order_zero]

theorem group_order.loop1.proof : group_order.loop1.Obligations := by
  vjl_auto2 [row_succ, row_nonneg, row_le, row_le', good_len', cnt_zero]
  case «group_order.loop1.post(order).1» => exact (go_math n0 (gens_raw gens n0) _ rfl).1
  case «group_order.loop1.post(order).2» =>
    exact (go_math n0 (gens_raw gens n0) order
      (horder.trans (by rw [show i = n by vjl_lia]; exact final_order good cov complete))).2

theorem group_order.loop2.proof : group_order.loop2.Obligations := by
  vjl_auto2 [row_pred, row_nonneg, row_le', good_len', cnt_yes, cnt_no, cnt_le]
  case «group_order.loop2.inv.loop1.horder» =>
    rw [horder, hcount, show j = n by vjl_lia]; exact order_step ilo hoff n0

theorem verified : Claims := by
  vjl_verify

end SchreierSims
