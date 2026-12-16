/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Specs

open Vjl Vjl.Logic

namespace Partitions

structure NextLoop (w C sums minsums old_x x old_lev lev old_cnt cnt v : List Int)
    (capped depth t s depth_2 t_2 s_2 : Int) : Prop where
  input : NextInput w C sums minsums old_x old_lev old_cnt v capped depth t s
  stack : Stack w C x lev cnt depth_2 t_2 s_2
  x_len : x.length = old_x.length
  sum : s_2 + usedSum w (frames lev cnt depth_2) = s + usedSum w (frames old_lev old_cnt depth)
  listed : Tail w C (frames old_lev old_cnt depth) x.length (s + usedSum w (frames old_lev old_cnt depth)) [] =
    Tail w C (frames lev cnt depth_2) x.length (s + usedSum w (frames old_lev old_cnt depth)) []
  lighter : weight (x.length + 1) (frames lev cnt depth_2) ≤ weight (x.length + 1) (frames old_lev old_cnt depth)

vjl_loop _next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1
  invariant NextLoop w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s depth_2 t_2 s_2
  decreasing (weight (x.length + 1) (frames lev cnt depth_2) : Int)

end Partitions
