/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.SchreierSims
import SchreierSims.Sifting
import Vjl.Proof.Logic.Verify

open SchreierSims.Specs renaming isperm_of → specIspermOf

open Vjl Vjl.Logic SSMath

namespace SchreierSims

abbrev tableCapacity : Int := 1058375744679798471

def cntI (T : List (List Int)) (off : Int) (j : Nat) : Nat :=
  ((List.range j).filter (fun l => T⟦off + l + 1⟧ ≠ [])).length

def row (i n : Int) : Int := i * n

def Perms (n : Int) (T : List (List Int)) : Prop :=
  ∀ a : Int, 1 ≤ a → a ≤ n * n → 0 < (T⟦a⟧).length → IsP n.toNat T⟦a⟧

abbrev Sifted (n : Int) (T : List (List Int)) (x y : List Int) : Prop :=
  (siftFrom n.toNat T (comp x y) 0).isSome = false

def ClosedUpTo (n : Int) (T : List (List Int)) (a : Int) : Prop :=
  ∀ x ∈ irange 1 a, ∀ y ∈ irange 1 (n * n), 0 < (T⟦x⟧).length → 0 < (T⟦y⟧).length → Sifted n T T⟦x⟧ T⟦y⟧

def RowDone (n : Int) (T : List (List Int)) (l : List Int) (b : Int) : Prop :=
  ∀ y ∈ irange 1 b, 0 < (T⟦y⟧).length → Sifted n T l T⟦y⟧

def orderUpTo (n : Int) (T : List (List Int)) (i : Nat) : Int :=
  ((List.range i).map (fun l => (levelCount n.toNat T l : Int) + 1)).prod

structure CompLoop (left right : List Int) (i n : Int) (result : List Int) : Prop where
  len_n : n = right.length
  lo : 0 ≤ i
  hi : i ≤ n
  len : result.length = right.length
  done : ∀ k ∈ irange 1 i, result⟦k⟧ = left⟦right⟦k⟧⟧

vjl_spec compose_tables returns fresh
  requires ∀ k ∈ irange 1 right.length, 1 ≤ right⟦k⟧ ∧ right⟦k⟧ ≤ left.length
  ensures result = comp left right ∧ result.length = right.length

vjl_loop compose_tables.loop1
  invariant CompLoop left right i n result
  decreasing n - i

structure InvLoop (table : List Int) (i n : Int) (result : List Int) : Prop where
  len_n : n = table.length
  perm : IsP table.length table
  lo : 0 ≤ i
  hi : i ≤ n
  len : result.length = table.length
  done : ∀ k ∈ irange 1 i, result⟦table⟦k⟧⟧ = k

vjl_spec invert_table returns fresh
  requires IsP table.length table
  ensures result = inv table.length table ∧ result.length = table.length

vjl_loop invert_table.loop1
  invariant InvLoop table i n result
  decreasing n - i

vjl_spec sift_insert modifies table
  requires 0 ≤ n ∧ n * n ≤ tableCapacity ∧ (table.length : Int) = n * n ∧ Perms n table ∧ IsP n.toNat g
  ensures table = insertT n.toNat old_table g ∧ (siftFrom n.toNat old_table g 0).isSome = result ∧
    (result = false → table = old_table)

structure SiftLoop (old_table table : List (List Int)) (n : Int) (g : List Int) (i offset : Int) (h : List Int) :
    Prop where
  tbl : table = old_table
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  len : (table.length : Int) = n * n
  perm : Perms n table
  lo : 0 ≤ i
  hi : i ≤ n
  hoff : offset = row i n
  hP : IsP n.toNat h
  sift : siftFrom n.toNat table g 0 = siftFrom n.toNat table h i.toNat

vjl_loop sift_insert.loop1
  invariant SiftLoop old_table table n g i offset h
  decreasing n - i

structure FillRows (generators : List (List Int)) (n i size : Int) (table : List (List Int)) (sentinel : List Int) :
    Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  gens : ∀ k ∈ irange 1 generators.length, specIspermOf generators⟦k⟧ n
  lo : 0 ≤ i
  hi : i ≤ n
  hsize : size = row i n
  len : (table.length : Int) = size
  sent : sentinel = []
  rows : table = List.replicate size.toNat []

structure FillCols (generators : List (List Int)) (n i size j : Int) (table : List (List Int)) (sentinel : List Int) :
    Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  gens : ∀ k ∈ irange 1 generators.length, specIspermOf generators⟦k⟧ n
  ilo : 1 ≤ i
  ihi : i ≤ n
  jlo : 0 ≤ j
  jhi : j ≤ n
  hsize : size + n = row i n + j
  len : (table.length : Int) = size
  sent : sentinel = []
  rows : table = List.replicate size.toNat []

structure GenLoop (generators : List (List Int)) (n k size : Int) (table : List (List Int)) : Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  gens : ∀ k ∈ irange 1 generators.length, specIspermOf generators⟦k⟧ n
  lo : 0 ≤ k
  hi : k ≤ generators.length
  hsize : size = n * n
  good : Good n.toNat generators table
  cov : Cov n.toNat (generators.take k.toNat) table

structure CloseLoop (generators : List (List Int)) (n : Int) (changed : Bool) (size : Int) (table : List (List Int)) :
    Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  hsize : size = n * n
  good : Good n.toNat generators table
  cov : Cov n.toNat generators table
  closed : changed = false → Complete n.toNat table

structure PairRows (generators : List (List Int)) (n : Int) (changed : Bool) (size : Int) (table : List (List Int))
    (a : Int) : Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  hsize : size = n * n
  good : Good n.toNat generators table
  cov : Cov n.toNat generators table
  lo : 0 ≤ a
  hi : a ≤ size
  closed : changed = false → ClosedUpTo n table a

structure PairCols (generators : List (List Int)) (n : Int) (changed : Bool) (size : Int) (table : List (List Int))
    (a b : Int) (left : List Int) : Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  hsize : size = n * n
  good : Good n.toNat generators table
  cov : Cov n.toNat generators table
  alo : 1 ≤ a
  ahi : a ≤ size
  blo : 0 ≤ b
  bhi : b ≤ size
  hleft : left = table⟦a⟧
  lpos : 0 < left.length
  closed : changed = false → ClosedUpTo n table (a - 1)
  row : changed = false → RowDone n table left b

vjl_spec sims_table returns fresh
  requires 0 ≤ n ∧ n * n ≤ tableCapacity ∧ ∀ k ∈ irange 1 generators.length, specIspermOf generators⟦k⟧ n
  ensures Good n.toNat generators result ∧ Cov n.toNat generators result ∧ Complete n.toNat result

vjl_loop sims_table.loop1 apart sentinel table
  invariant FillRows generators n i size table sentinel
  decreasing n - i

vjl_loop sims_table.loop2 apart sentinel table
  invariant FillCols generators n i size j table sentinel
  decreasing n - i + 1, n - j

vjl_loop sims_table.loop3
  invariant GenLoop generators n k size table
  decreasing generators.length - k

vjl_loop sims_table.loop4
  invariant CloseLoop generators n changed size table
  decreasing empties table + (if changed then 1 else 0), 0

vjl_loop sims_table.loop5
  invariant PairRows generators n changed size table a
  decreasing empties table + (if changed then 1 else 0), 1, size - a

vjl_loop sims_table.loop6
  invariant PairCols generators n changed size table a b left
  decreasing empties table + (if changed then 1 else 0), 1, size - a + 1, size - b

structure StrongLoop (generators : List (List Int)) (n c : Int) (strong : List (List Int)) (size : Int)
    (table : List (List Int)) : Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  gens : ∀ k ∈ irange 1 generators.length, specIspermOf generators⟦k⟧ n
  hsize : size = table.length
  good : Good n.toNat generators table
  cov : Cov n.toNat generators table
  lo : 0 ≤ c
  hi : c ≤ size
  strong : strong = entries (table.take c.toNat)

vjl_spec schreier_sims

vjl_loop schreier_sims.loop1 apart table strong
  invariant StrongLoop generators n c strong size table
  decreasing size - c

structure SiftTest (generators : List (List Int)) (n : Int) (g : List Int) (i offset : Int) (h : List Int)
    (table : List (List Int)) : Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  gens : ∀ k ∈ irange 1 generators.length, specIspermOf generators⟦k⟧ n
  gP : specIspermOf g n
  good : Good n.toNat generators table
  cov : Cov n.toNat generators table
  complete : Complete n.toNat table
  lo : 0 ≤ i
  hi : i ≤ n
  hoff : offset = row i n
  hP : IsP n.toNat h
  sift : siftFrom n.toNat table g 0 = siftFrom n.toNat table h i.toNat

vjl_spec contains

vjl_loop contains.loop1
  invariant SiftTest generators n g i offset h table
  decreasing n - i

structure OrderRows (generators : List (List Int)) (n i offset order : Int) (table : List (List Int)) : Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  gens : ∀ k ∈ irange 1 generators.length, specIspermOf generators⟦k⟧ n
  good : Good n.toNat generators table
  cov : Cov n.toNat generators table
  complete : Complete n.toNat table
  lo : 0 ≤ i
  hi : i ≤ n
  hoff : offset = row i n
  horder : order = orderUpTo n table i.toNat

structure OrderCols (generators : List (List Int)) (n i offset order : Int) (table : List (List Int)) (j count : Int) :
    Prop where
  n0 : 0 ≤ n
  nn : n * n ≤ tableCapacity
  gens : ∀ k ∈ irange 1 generators.length, specIspermOf generators⟦k⟧ n
  good : Good n.toNat generators table
  cov : Cov n.toNat generators table
  complete : Complete n.toNat table
  ilo : 1 ≤ i
  ihi : i ≤ n
  hoff : offset + n = row i n
  jlo : 0 ≤ j
  jhi : j ≤ n
  hcount : count = 1 + (cntI table offset j.toNat : Int)
  horder : order = orderUpTo n table (i - 1).toNat

vjl_spec group_order

vjl_loop group_order.loop1
  invariant OrderRows generators n i offset order table
  decreasing n - i

vjl_loop group_order.loop2
  invariant OrderCols generators n i offset order table j count
  decreasing n - i + 1, n - j

vjl_program

end SchreierSims
