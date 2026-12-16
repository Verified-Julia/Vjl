/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.Specs


open Vjl Vjl.Logic

namespace Partitions

structure CapLoop (old_C C old_sums sums : List Int) (n k : Int) (v w mu : List Int) (r : Int)
    (l_next l_iter : Int × Int × Unit) : Prop where
  input : CapInput old_C old_sums n k v w mu r
  C_len : C.length = old_C.length
  sums_len : sums.length = old_sums.length
  C_zero : C⟦1⟧ = 0
  sums_zero : sums⟦1⟧ = 0
  l_lo : 1 ≤ l_next.1
  l_hi : l_next.1 ≤ r
  state : l_next.2.1 = l_next.1
  stop : l_iter.2.1 = r
  caps : ∀ j : Nat, 1 ≤ j → (j : Int) < l_next.1 → cap C j = available n k v mu j
  prefixes : ∀ j : Nat, (j : Int) < l_next.1 → sums⟦(j : Int) + 1⟧ = availablePrefix n k v mu j
  counts : C⟦l_next.1⟧ ≤ sums⟦l_next.1⟧

vjl_loop _capacities__vec_i64__vec_i64__i64__i64__vec_i64__vec_i64__vec_i64__i64!.loop1
  invariant CapLoop old_C C old_sums sums n k v w mu r l_next l_iter
  decreasing r - l_next.1

structure MinScan (old_minsums minsums C w : List Int) (k l t : Int) : Prop where
  input : MinInput old_minsums C w k
  len : minsums.length = old_minsums.length
  t_lo : 1 ≤ t
  t_hi : t ≤ k
  l_lo : 1 ≤ l
  l_hi : l ≤ (C.length : Int) - 1
  behind : C⟦l⟧ < t
  ahead : t - 1 ≤ C⟦l + 1⟧
  zero : minsums⟦1⟧ = 0
  steps : ∀ j : Int, 1 ≤ j → j < t → ∃ i : Nat, 1 ≤ i ∧ i ≤ C.length - 1 ∧ C⟦(i : Int)⟧ < j ∧ j ≤ C⟦(i : Int) + 1⟧ ∧
    minsums⟦j + 1⟧ = minsums⟦j⟧ + w⟦(i : Int)⟧
  closed : minsums⟦t⟧ = prefixSum w C (l.toNat - 1) + (t - 1 - C⟦l⟧) * w⟦l⟧

structure MinLoop (old_minsums minsums C w : List Int) (k l : Int) (t_next t_iter : Int × Int × Unit) : Prop where
  scan : MinScan old_minsums minsums C w k l t_next.1
  state : t_next.2.1 = t_next.1
  stop : t_iter.2.1 = k

structure MinInner (old_minsums minsums C w : List Int) (k l t : Int) (t_iter : Int × Int × Unit) (t_state : Int) :
    Prop where
  scan : MinScan old_minsums minsums C w k l t
  state : t_state = t
  stop : t_iter.2.1 = k

vjl_loop _minsums__vec_i64__vec_i64__vec_i64__i64!.loop1
  invariant MinLoop old_minsums minsums C w k l t_next t_iter
  decreasing k - t_next.1, (C.length : Int) + 1

vjl_loop _minsums__vec_i64__vec_i64__vec_i64__i64!.loop2
  invariant MinInner old_minsums minsums C w k l t t_iter t_state
  decreasing k - t, (C.length : Int) - l

end Partitions
