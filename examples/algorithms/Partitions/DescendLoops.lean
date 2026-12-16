/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Specs

open Vjl Vjl.Logic

namespace Partitions

structure Progress (w C : List Int) (K : Int) (base extra : List (Int × Int)) (t s top t' s' bound : Int) : Prop where
  desc : Desc K top extra
  bound_lo : 0 ≤ bound
  bound_hi : bound ≤ floor top extra
  count : t' + used extra = t
  sum : s' + usedSum w extra = s
  listed : (Lst w C top.toNat t s).map (parts w base ++ ·) =
    (Lst w C bound.toNat t' s').map (parts w (base ++ extra) ++ ·) ++ Tail w C extra t s (parts w base)
  settled : t' = 0 → s' = 0

structure DescendCore (w C sums minsums old_x x old_lev lev old_cnt cnt v : List Int)
    (capped depth t s top k depth' t' s' bound : Int) : Prop where
  input : DescendInput w C sums minsums old_x old_lev old_cnt v capped depth t s top
  x_len : x.length = old_x.length
  lev_len : lev.length = old_lev.length
  cnt_len : cnt.length = old_cnt.length
  k_eq : k = x.length
  depth_lo : 0 ≤ depth'
  depth_hi : depth' ≤ lev.length
  t_lo : 0 ≤ t'
  s_lo : 0 ≤ s'
  extends_old : frames lev cnt depth' = frames old_lev old_cnt depth ++ added old_lev old_cnt lev cnt depth depth'
  progress : Progress w C x.length (frames old_lev old_cnt depth) (added old_lev old_cnt lev cnt depth depth')
    t s top t' s' bound

structure DescendOuter (w C sums minsums old_x x old_lev lev old_cnt cnt v : List Int)
    (capped depth t s top : Int) (found : Bool) (k depth' t' s' top' : Int) : Prop where
  core : DescendCore w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' top'
  found_eq : found = true
  filled : x.take (x.length - t').toNat = parts w (frames lev cnt depth')

structure DescendBisect (w C sums minsums old_x x old_lev lev old_cnt cnt v : List Int)
    (capped depth t s top : Int) (found : Bool) (k hi lo l depth' t' s' : Int) : Prop where
  core : DescendCore w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' l
  found_eq : found = true
  filled : x.take (x.length - t').toNat = parts w (frames lev cnt depth')
  l_lo : 1 ≤ l
  t_pos : 0 < t'
  lo_lo : 1 ≤ lo
  lo_cap : t' - C⟦l⟧ ≤ lo
  order : lo ≤ hi
  hi_cap : hi ≤ C⟦l + 1⟧ - C⟦l⟧
  hi_t : hi ≤ t'
  feasible : minsums⟦t' - lo + 1⟧ ≤ s' - lo * w⟦l⟧
  maximal : Lst w C l.toNat t' s' = Below w C l.toNat (hi.toNat + 1) t' s'

structure DescendFill (w C sums minsums old_x x old_lev lev old_cnt cnt v : List Int)
    (capped depth t s top : Int) (found : Bool) (k : Int) (i_next : Int × Int × Unit) (a l depth' t' s' : Int)
    (i_iter : Int × Int × Unit) : Prop where
  core : DescendCore w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s top k depth'
    (t' - a) (s' - a * w⟦l⟧) (l - 1)
  found_eq : found = true
  a_lo : 1 ≤ a
  t_hi : t' ≤ k
  l_hi : l ≤ w.length
  w_pos : 0 < w⟦l⟧
  stop : i_iter.2.1 = k - t' + a
  cur_lo : k - t' + 1 ≤ i_next.1
  cur_hi : i_next.1 ≤ k - t' + a
  state : i_next.2.1 = i_next.1
  filled : x.take (i_next.1 - 1).toNat ++ List.replicate (k - t' + a - (i_next.1 - 1)).toNat w⟦l⟧ =
    parts w (frames lev cnt depth')

vjl_loop _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop1
  invariant DescendOuter w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s top found k depth_2 t_2 s_2 top_2
  decreasing t_2, 2, 0

vjl_loop _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop2
  invariant DescendBisect w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s top found k hi lo l depth_2 t_2 s_2
  decreasing t_2, 1, hi - lo

vjl_loop _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds!.loop3
  invariant DescendFill w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s top found k i_next a l depth_2 t_2 s_2 i_iter
  decreasing t_2, 0, i_iter.2.1 - i_next.1

end Partitions
