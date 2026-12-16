/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Specs

open Vjl Vjl.Logic

namespace Partitions

structure SearchInput (x w lev cnt : List Int) (n : Int) (C sums minsums : List Int) (capped : Int) (v : List Int) :
    Prop where
  same : w = v
  tables : Tables w C sums minsums capped x.length
  lev_len : (lev.length : Int) = min (x.length : Int) ((C.length : Int) - 1)
  cnt_len : cnt.length = lev.length
  n_lo : 0 ≤ n
  settled : x.length = 0 → n = 0

structure Same (x p : List Int) (i : Int) : Prop where
  length : x.length = p.length
  i_lo : 0 ≤ i
  i_hi : i ≤ x.length
  agree : ∀ j : Int, 1 ≤ j → j ≤ i → x⟦j⟧ = p⟦j⟧

vjl_spec _same__vec_i64__vec_i64
  ensures result = decide (x = p)

vjl_loop _same__vec_i64__vec_i64.loop1
  invariant Same x p i
  decreasing x.length - i

vjl_spec _in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64! modifies x lev cnt apart w x C x sums x minsums x v x w lev C lev sums lev minsums lev v lev w cnt C cnt sums cnt minsums cnt v cnt x lev x cnt lev cnt p x p lev p cnt
  requires SearchInput x w lev cnt n C sums minsums capped v
  ensures result = decide (p ∈ Lst w C (C.length - 1) old_x.length n)

structure Listing (p old_x x w old_lev lev old_cnt cnt : List Int) (n : Int) (C sums minsums : List Int) (capped : Int)
    (v : List Int) (depth t s : Int) (found : Bool) : Prop where
  input : SearchInput old_x w old_lev old_cnt n C sums minsums capped v
  x_len : x.length = old_x.length
  stack : Stack w C x lev cnt depth t s
  total : s + usedSum w (frames lev cnt depth) = n
  listed : ∃ seen : List (List Int), p ∉ seen ∧ Lst w C (C.length - 1) x.length n =
    seen ++ (if found then [x] else []) ++ Tail w C (frames lev cnt depth) x.length n []
  done : found = true → t = 0
  exhausted : found = false → depth = 0

vjl_loop _in_partitions__vec_i64__vec_i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64!.loop1
  invariant Listing p old_x x w old_lev lev old_cnt cnt n C sums minsums capped v depth t s found
  decreasing (if found then 1 else 0), (weight (x.length + 1) (frames lev cnt depth) : Int)

vjl_spec _in_partitions__vec_i64__i64__i64__vec_i64__vec_i64
  requires in_partitions.requires p n k v mu
  ensures in_partitions.ensures p n k v mu result

vjl_spec in_partitions

end Partitions
