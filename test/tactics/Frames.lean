/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Frames
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace Frames

vjl_spec room_sum
vjl_loop room_sum.loop1
  invariant 0 ≤ i ∧ i ≤ n ∧ 0 ≤ acc ∧ acc ≤ i * 32767
  decreasing n - i

vjl_spec clear_upto!
vjl_loop clear_upto!.loop1
  invariant 1 ≤ i ∧ i ≤ n + 1 ∧ buf.length = old_buf.length
  decreasing n + 1 - i

vjl_spec bump_first!
vjl_loop bump_first!.loop1
  invariant 1 ≤ i ∧ i ≤ sorted.length ∧ count.length = sorted.length
  decreasing sorted.length + 1 - i

vjl_spec grid_sum
vjl_loop grid_sum.loop1
  invariant 0 ≤ i ∧ i < n ∧ 0 ≤ total ∧ total ≤ i * 51 * 50
  decreasing n - i, 1
vjl_loop grid_sum.loop2
  invariant 0 ≤ j ∧ j < step ∧ 0 ≤ total ∧ total ≤ i * 51 * 50 + j * 50
  decreasing n - i, 0, step - j

vjl_spec clamp_small
vjl_spec sum_clamped
vjl_loop sum_clamped.loop1
  invariant 0 ≤ i ∧ i ≤ n ∧ 0 ≤ acc ∧ acc ≤ i * 100
  decreasing n - i

vjl_spec split_pair
vjl_spec sum_pair
vjl_loop sum_pair.loop1
  invariant 0 ≤ i ∧ i ≤ 10 ∧ 0 ≤ acc ∧ acc ≤ i * 101
  decreasing 10 - i

vjl_spec next_pair
  requires 0 ≤ n ∧ n ≤ 100
  ensures result.1 = n ∧ result.2.1 = decide (5 < n) ∧ result.2.2.1 = n + 1
vjl_spec sum_next
vjl_loop sum_next.loop1
  invariant 0 ≤ i ∧ i ≤ 10 ∧ 0 ≤ acc ∧ acc ≤ i * 101
  decreasing 10 - i

vjl_program

/--
info: loop1 keeps:
  before₁ : ¬32768 ≤ room
  before₂ : ¬room < 0
  before₃ : 0 < n
-/
#guard_msgs in
#vjl_frame room_sum.loop1

/--
info: loop1 keeps:
  lim_def : lim = ↑old_buf.length
  before : 1 ≤ n
-/
#guard_msgs in
#vjl_frame clear_upto!.loop1

/--
info: loop1 keeps:
  sorted_def : sorted = old_sorted
  before₁ : ↑sorted.length ≤ (IntTy.i64.max - 2) / 8
  before₂ : 1 ≤ ↑sorted.length
-/
#guard_msgs in
#vjl_frame bump_first!.loop1

/--
info: loop1 keeps:
  step_def : step = w + 1
  before₁ : ¬50 < w
  before₂ : 0 < n
-/
#guard_msgs in
#vjl_frame grid_sum.loop1

/--
info: loop2 keeps:
  outer₁ : 0 ≤ i
  outer₂ : i < n
  before₁ : 0 < step
  step_def : step = w + 1
  before₂ : ¬50 < w
  before₃ : 0 < n
-/
#guard_msgs in
#vjl_frame grid_sum.loop2

/--
info: loop1 keeps:
  clamp_small_post : clamp_small.ensures x c
  before : 0 < n
-/
#guard_msgs in
#vjl_frame sum_clamped.loop1

/--
info: loop1 keeps:
  split_pair_post : split_pair.ensures n (a, b)
-/
#guard_msgs in
#vjl_frame sum_pair.loop1

/--
info: loop1 keeps:
  next_pair_post₁ : a = n
  next_pair_post₂ : big = decide (5 < n)
  next_pair_post₃ : b = n + 1
-/
#guard_msgs in
#vjl_frame sum_next.loop1

theorem verified : Claims := by vjl_verify

end Frames
