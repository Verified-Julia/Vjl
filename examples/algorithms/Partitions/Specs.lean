/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Partitions
import Partitions.Arithmetic
import Partitions.Reference


open Vjl Vjl.Logic

namespace Partitions

local notation "lengthLimit" => (1152921504606846974 : Int)

structure Gallop (a : List Int) (y hi lo step hi_2 : Int) : Prop where
  top : hi ≤ a.length
  small : hi ≤ lengthLimit + 1
  cur_lo : 1 ≤ hi_2
  cur_hi : hi_2 ≤ hi
  above : y < a⟦hi_2⟧
  gap : lo = hi_2 - step
  step_lo : 1 ≤ step
  step_hi : step ≤ hi - hi_2 + 1

structure Bisect (a : List Int) (y hi lo hi_2 : Int) : Prop where
  top : hi ≤ a.length
  small : hi ≤ lengthLimit + 1
  lo_lo : 0 ≤ lo
  lo_hi : lo < hi_2
  cur_hi : hi_2 ≤ hi
  above : y < a⟦hi_2⟧
  below : lo = 0 ∨ a⟦lo⟧ ≤ y

vjl_spec _search_down__vec_i64__i64__i64__inbounds
  requires 0 ≤ hi ∧ hi ≤ a.length ∧ hi ≤ lengthLimit + 1
  ensures 0 ≤ result ∧ result ≤ hi ∧ (result = 0 ∨ a⟦result⟧ ≤ y) ∧ (result = hi ∨ y < a⟦result + 1⟧)

vjl_loop _search_down__vec_i64__i64__i64__inbounds.loop1
  invariant Gallop a y hi lo step hi_2
  decreasing hi_2

vjl_loop _search_down__vec_i64__i64__i64__inbounds.loop2
  invariant Bisect a y hi lo hi_2
  decreasing hi_2 - lo

vjl_spec _add_capped__i128__i64
  requires IntTy.i128.InRange (x + y)
  ensures result = x + y

vjl_spec _add_capped__i64__i64
  requires IntTy.i64.InRange (x + y)
  ensures result = x + y

vjl_spec _add_capped__i64__i64__inbounds
  requires IntTy.i64.InRange (x + y)
  ensures result = x + y

structure MaxInput (C w : List Int) (l t : Int) : Prop where
  l_lo : 0 ≤ l
  l_C : l < C.length
  l_w : l ≤ w.length
  l_small : l ≤ lengthLimit
  levels : Levels w C l.toNat
  capacity : t ≤ C⟦l + 1⟧
  product : ∀ j : Nat, 1 ≤ j → j ≤ l.toNat → cap C j * w⟦(j : Int)⟧ ≤ IntTy.i64.max

structure MaxLoop (C w : List Int) (l t m l_2 t_2 : Int) : Prop where
  input : MaxInput C w l t
  cur_lo : 0 ≤ l_2
  cur_hi : l_2 ≤ l
  capacity : t_2 ≤ C⟦l_2 + 1⟧
  total : m + MaxS w C l_2.toNat t_2 = MaxS w C l.toNat t
  m_lo : 0 ≤ m
  m_hi : m ≤ (l - l_2) * IntTy.i64.max

vjl_spec _max_sum_capped__vec_i64__vec_i64__i64__i64__type_i128
  requires MaxInput C w l t
  ensures result = MaxS w C l.toNat t

vjl_loop _max_sum_capped__vec_i64__vec_i64__i64__i64__type_i128.loop1
  invariant MaxLoop C w l t m l_2 t_2
  decreasing l_2

vjl_spec _max_sum_capped__vec_i64__vec_i64__i64__i64__type_i64__inbounds
  requires False
  ensures True

vjl_loop _max_sum_capped__vec_i64__vec_i64__i64__i64__type_i64__inbounds.loop1
  invariant False

vjl_spec _capped_level__vec_i64__vec_i64__i64__i64__i128
  requires M ≤ IntTy.i64.max ∧ r ≤ lengthLimit
  ensures result = r + 1

vjl_loop _capped_level__vec_i64__vec_i64__i64__i64__i128.loop1
  invariant False

structure SumInput (C w sums : List Int) (capped l t : Int) : Prop where
  capped_eq : capped = C.length
  capped_small : capped ≤ lengthLimit + 1
  C_len : 1 ≤ C.length
  w_len : (C.length : Int) - 1 ≤ w.length
  sums_len : sums.length = C.length
  levels : Levels w C (C.length - 1)
  table : SumTable w C (C.length - 1) sums
  fits : sums⟦(C.length : Int)⟧ ≤ IntTy.i64.max
  l_lo : 0 ≤ l
  l_hi : l < C.length
  t_lo : 0 ≤ t
  t_hi : t ≤ C⟦l + 1⟧

vjl_spec _max_sum__vec_i64__vec_i64__vec_i64__i64__i64__i64__inbounds
  requires SumInput C w sums capped l t
  ensures result = MaxS w C l.toNat t

def frames (lev cnt : List Int) (depth : Int) : List (Int × Int) := (lev.zip cnt).take depth.toNat

def floor : Int → List (Int × Int) → Int
  | top, [] => top
  | _, (l, _) :: rest => floor (l - 1) rest

theorem floor_append (top : Int) (f g : List (Int × Int)) : floor top (f ++ g) = floor (floor top f) g := by
  induction f generalizing top with
  | nil => rfl
  | cons frame f ih =>
    obtain ⟨l, a⟩ := frame
    exact ih (l - 1)

theorem floor_le {K top : Int} {g : List (Int × Int)} (descending : Desc K top g) : floor top g ≤ top := by
  induction g generalizing top with
  | nil => exact Int.le_refl _
  | cons frame g ih =>
    obtain ⟨l, a⟩ := frame
    obtain ⟨-, below, -, -, rest⟩ := descending
    have previous : floor (l - 1) g ≤ l - 1 := ih rest
    have same : floor top ((l, a) :: g) = floor (l - 1) g := rfl
    lia

theorem Desc_append_iff {K top : Int} {f g : List (Int × Int)} :
    Desc K top (f ++ g) ↔ Desc K top f ∧ Desc K (floor top f) g := by
  induction f generalizing top with
  | nil => simp [Desc, floor]
  | cons frame f ih =>
    obtain ⟨l, a⟩ := frame
    simp [Desc, floor, ih]
    grind

def prefixSum (w C : List Int) : Nat → Int
  | 0 => 0
  | j + 1 => prefixSum w C j + cap C (j + 1) * w⟦((j + 1 : Nat) : Int)⟧

structure Tables (w C sums minsums : List Int) (capped k : Int) : Prop where
  capped_eq : capped = C.length
  capped_small : capped ≤ lengthLimit + 1
  C_len : 1 ≤ C.length
  w_len : (C.length : Int) - 1 ≤ w.length
  sums_len : sums.length = C.length
  mins_len : (minsums.length : Int) = k + 1
  levels : Levels w C (C.length - 1)
  sumT : SumTable w C (C.length - 1) sums
  minT : MinTable w C (C.length - 1) k minsums
  fits : sums⟦(C.length : Int)⟧ ≤ IntTy.i64.max
  cap_pos : 0 < k → ∀ j : Nat, 1 ≤ j → j ≤ C.length - 1 → 1 ≤ cap C j

structure Stack (w C x lev cnt : List Int) (depth t s : Int) : Prop where
  depth_lo : 0 ≤ depth
  depth_hi : depth ≤ lev.length
  lev_len : (lev.length : Int) = min (x.length : Int) ((C.length : Int) - 1)
  cnt_len : cnt.length = lev.length
  desc : Desc x.length ((C.length : Int) - 1) (frames lev cnt depth)
  t_lo : 0 ≤ t
  t_eq : t + used (frames lev cnt depth) = x.length
  s_lo : 0 ≤ s
  s_fit : s + usedSum w (frames lev cnt depth) ≤ IntTy.i64.max
  pre : x.take (x.length - t).toNat = parts w (frames lev cnt depth)

def added (old_lev old_cnt lev cnt : List Int) (depth depth' : Int) : List (Int × Int) :=
  (frames lev cnt depth').drop (frames old_lev old_cnt depth).length

structure Descended (w C old_x x old_lev lev old_cnt cnt : List Int) (depth t s top : Int)
    (found : Bool) (depth' t' s' : Int) : Prop where
  stack : Stack w C x lev cnt depth' t' s'
  x_len : x.length = old_x.length
  extends_old : frames lev cnt depth' = frames old_lev old_cnt depth ++ added old_lev old_cnt lev cnt depth depth'
  desc : Desc x.length top (added old_lev old_cnt lev cnt depth depth')
  sum : s' + usedSum w (frames lev cnt depth') = s + usedSum w (frames old_lev old_cnt depth)
  listed : (Lst w C top.toNat t s).map (parts w (frames old_lev old_cnt depth) ++ ·) =
    (if found then [x] else []) ++
      Tail w C (added old_lev old_cnt lev cnt depth depth') t s (parts w (frames old_lev old_cnt depth))
  done : found = true → t' = 0

structure DescendInput (w C sums minsums x lev cnt v : List Int) (capped depth t s top : Int) : Prop where
  same : w = v
  tables : Tables w C sums minsums capped x.length
  stack : Stack w C x lev cnt depth t s
  top_lo : 0 ≤ top
  top_hi : top ≤ floor ((C.length : Int) - 1) (frames lev cnt depth)
  settled : t = 0 → s = 0

vjl_spec _descend__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64__i64__inbounds! modifies x lev cnt apart w x C x sums x minsums x v x w lev C lev sums lev minsums lev v lev w cnt C cnt sums cnt minsums cnt v cnt x lev x cnt lev cnt
  requires DescendInput w C sums minsums x lev cnt v capped depth t s top
  ensures Descended w C old_x x old_lev lev old_cnt cnt depth t s top result.1 result.2.1 result.2.2.1 result.2.2.2.1

structure Advanced (w C old_x x old_lev lev old_cnt cnt : List Int) (depth t s : Int)
    (found : Bool) (depth' t' s' : Int) : Prop where
  stack : Stack w C x lev cnt depth' t' s'
  x_len : x.length = old_x.length
  sum : s' + usedSum w (frames lev cnt depth') = s + usedSum w (frames old_lev old_cnt depth)
  listed : Tail w C (frames old_lev old_cnt depth) x.length (s + usedSum w (frames old_lev old_cnt depth)) [] =
    (if found then [x] else []) ++
      Tail w C (frames lev cnt depth') x.length (s + usedSum w (frames old_lev old_cnt depth)) []
  done : found = true → t' = 0 ∧
    weight (x.length + 1) (frames lev cnt depth') < weight (x.length + 1) (frames old_lev old_cnt depth)
  exhausted : found = false → depth' = 0

structure NextInput (w C sums minsums x lev cnt v : List Int) (capped depth t s : Int) : Prop where
  same : w = v
  tables : Tables w C sums minsums capped x.length
  stack : Stack w C x lev cnt depth t s

vjl_spec _next__vec_i64__vec_i64__vec_i64__vec_i64__i64__i64__i64__vec_i64__vec_i64__vec_i64__i64__vec_i64! modifies x lev cnt apart w x C x sums x minsums x v x w lev C lev sums lev minsums lev v lev w cnt C cnt sums cnt minsums cnt v cnt x lev x cnt lev cnt
  requires NextInput w C sums minsums x lev cnt v capped depth t s
  ensures Advanced w C old_x x old_lev lev old_cnt cnt depth t s result.1 result.2.1 result.2.2.1 result.2.2.2.1

structure CapInput (C sums : List Int) (n k : Int) (v w mu : List Int) (r : Int) : Prop where
  same : w = v
  values : valuesInput v mu
  n_lo : 0 ≤ n
  k_lo : 0 ≤ k
  r_lo : 0 ≤ r
  r_hi : r ≤ v.length
  C_len : (C.length : Int) = r + 1
  sums_len : (sums.length : Int) = r + 1
  C_zero : C⟦1⟧ = 0
  sums_zero : sums⟦1⟧ = 0
  small : ∀ j : Int, 1 ≤ j → j ≤ r → v⟦j⟧ ≤ n
  fit : availableSum n k v mu ≤ IntTy.i64.max

structure CapOutput (old_C C old_sums sums : List Int) (n k : Int) (v mu : List Int) (r : Int) : Prop where
  C_len : C.length = old_C.length
  sums_len : sums.length = old_sums.length
  C_zero : C⟦1⟧ = 0
  caps : ∀ j : Nat, 1 ≤ j → j ≤ r.toNat → cap C j = available n k v mu j
  table : SumTable v C r.toNat sums

vjl_spec _capacities__vec_i64__vec_i64__i64__i64__vec_i64__vec_i64__vec_i64__i64! modifies C sums apart v C w C mu C v sums w sums mu sums C sums
  requires CapInput C sums n k v w mu r
  ensures CapOutput old_C C old_sums sums n k v mu r

structure MinInput (minsums C w : List Int) (k : Int) : Prop where
  k_lo : 0 ≤ k
  mins_len : (minsums.length : Int) = k + 1
  C_len : 1 ≤ C.length
  C_small : (C.length : Int) ≤ lengthLimit + 1
  w_len : (C.length : Int) - 1 ≤ w.length
  levels : Levels w C (C.length - 1)
  capacity : k ≤ C⟦(C.length : Int)⟧
  fits : prefixSum w C (C.length - 1) ≤ IntTy.i64.max

vjl_spec _minsums__vec_i64__vec_i64__vec_i64__i64! modifies minsums apart C minsums w minsums
  requires MinInput minsums C w k
  ensures minsums.length = old_minsums.length ∧ MinTable w C (C.length - 1) k minsums

end Partitions
