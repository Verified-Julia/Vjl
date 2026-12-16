/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace IndexLaws

example (xs : List Int) (n k : Int) (h0 : 0 ≤ n) (h1 : 1 ≤ k) (h2 : k ≤ n) : (xs.take n.toNat)⟦k⟧ = xs⟦k⟧ :=
  idx_take xs n.toNat k h1 (by lia)

example (xs : List Int) (n : Int) (h0 : 0 ≤ n) (h1 : n ≤ xs.length) : ((xs.take n.toNat).length : Int) = n :=
  length_take_toNat xs n h0 h1

example (xs : List Int) (n k : Int) (h0 : 0 ≤ n) (h1 : 1 ≤ k) : (xs.drop n.toNat)⟦k⟧ = xs⟦n + k⟧ := by
  rw [idx_drop xs n.toNat k h1, Int.toNat_of_nonneg h0]

example (xs : List Int) (i v : Int) : (xs⟦i ↦ v⟧).length = xs.length := length_iset xs i v

example (xs : List Int) (nin op v : Int) (h0 : 0 ≤ nin) (h : nin < op) :
    (xs⟦op ↦ v⟧).take nin.toNat = xs.take nin.toNat :=
  take_iset_of_lt xs nin.toNat op v (by lia)

example (xs : List Int) (n i v : Int) (h1 : 1 ≤ i) (h : i ≤ n) :
    (xs⟦i ↦ v⟧).drop n.toNat = xs.drop n.toNat :=
  drop_iset_of_le xs n.toNat i v h1 (by lia)

example (xs : List Int) (i v : Int) (h1 : 1 ≤ i) (h2 : i ≤ xs.length) :
    (xs⟦i ↦ v⟧).take i.toNat = xs.take (i - 1).toNat ++ [v] :=
  take_iset_self xs i v h1 h2

example (n : Int) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ n) : (List.replicate n.toNat (7 : Int))⟦k⟧ = 7 :=
  idx_replicate _ _ h1 (by lia)

example (v : List Int) (x : Int) : x ∈ v ↔ ∃ j : Int, 1 ≤ j ∧ j ≤ v.length ∧ v⟦j⟧ = x := mem_iff_idx v x

example (S : List Int) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 320) (k : Int) : 0 ≤ S⟦k⟧ ∧ S⟦k⟧ < 320 :=
  forall_idx_default hS (by decide) k

example (xs ys : List Int) (n : Int) (hx : n ≤ xs.length) (hy : n ≤ ys.length)
    (h : ∀ k, 1 ≤ k → k ≤ n → xs⟦k⟧ = ys⟦k⟧) : xs.take n.toNat = ys.take n.toNat :=
  take_ext_idx hx hy h

example (l : List Int) (nin : Int) : slice l 1 nin = l.take nin.toNat := slice_one l nin

example (l : List Int) (a b k : Int) (ha : 1 ≤ a) (h1 : 1 ≤ k) (h2 : k ≤ b - a + 1) :
    (slice l a b)⟦k⟧ = l⟦a + k - 1⟧ :=
  idx_slice l ha h1 h2

example (T : List Nat) (m k : Nat) (x d : Nat) (h : m ≠ k) : (T.set m x).getD k d = T.getD k d :=
  getD_set_ne T x d h

example (T : List Nat) (m : Nat) (x d : Nat) (h : m < T.length) : (T.set m x).getD m d = x :=
  getD_set_self T x d h

example (f : Int → Int) (i : Int) (h : 0 ≤ i) : (irange 1 i).map f ++ [f (i + 1)] = (irange 1 (i + 1)).map f :=
  (map_irange_snoc f (by lia)).symm

example (a : Nat) (x : Int) : (List.replicate a x).sum = (a : Int) * x := sum_replicate_int a x

example (d : List Int) (i : Int) (h1 : 1 ≤ i) (h2 : i ≤ d.length) :
    ((irange 1 d.length).map (fun k => if k = i then d⟦k⟧ else 0)).sum = d⟦i⟧ := by
  rw [sum_irange_single _ (k := i) ⟨h1, h2⟩ (fun j _ _ hj => ite_eq_right hj), ite_eq_left rfl]

example (g : Int → Int) (a b : Int) (h : ∀ j, a ≤ j → j ≤ b → g j = 0) : ((irange a b).map g).sum = 0 :=
  sum_irange_zero g h

end IndexLaws
