/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Partitions
import Partitions.Pruning


open Partitions.Specs renaming is_partition.value → isPartition

open Vjl

namespace Partitions

structure Input (n k : Int) (v mu : List Int) (r : Nat) (C : List Int) : Prop where
  n_nonneg : 0 ≤ n
  k_nonneg : 0 ≤ k
  values : valuesInput v mu
  r_le : r ≤ v.length
  small : ∀ j : Int, 1 ≤ j → j ≤ r → v⟦j⟧ ≤ n
  large : ∀ j : Int, r < j → j ≤ v.length → n < v⟦j⟧
  C_zero : C⟦1⟧ = 0
  caps : ∀ j : Nat, 1 ≤ j → j ≤ r → cap C j = available n k v mu j

def availablePrefix (n k : Int) (v mu : List Int) (j : Nat) : Int :=
  ((irange 1 j).map fun i => available n k v mu i * v⟦i⟧).sum

variable {n k : Int} {v mu C sums : List Int} {r : Nat}

theorem le_min3 {a b c x : Int} (ha : x ≤ a) (hb : x ≤ b) (hc : x ≤ c) : x ≤ min (min a b) c :=
  Int.le_min.mpr ⟨Int.le_min.mpr ⟨ha, hb⟩, hc⟩

theorem values_pos (values : valuesInput v mu) (j : Int) (positive : 1 ≤ j) (inside : j ≤ v.length) :
    0 < v⟦j⟧ ∧ 0 < mu⟦j⟧ :=
  ⟨values.2.2.1 j (mem_irange.mpr ⟨positive, inside⟩), values.2.2.2 j (mem_irange.mpr ⟨positive, values.1 ▸ inside⟩)⟩

theorem available_eq (_ : valuesInput v mu) (j : Int) (positive : 1 ≤ j) (inside : j ≤ v.length)
    (small : v⟦j⟧ ≤ n) : available n k v mu j = min (min mu⟦j⟧ k) (n.tdiv v⟦j⟧) := by
  unfold available
  rw [ite_eq_left ⟨⟨positive, inside⟩, small⟩]

theorem available_nonneg (values : valuesInput v mu) (n_nonneg : 0 ≤ n) (k_nonneg : 0 ≤ k) (j : Int) :
    0 ≤ available n k v mu j := by
  unfold available
  split
  next usable =>
    have pos := values_pos values j usable.1.1 usable.1.2
    exact le_min3 (Int.le_of_lt pos.2) k_nonneg (tdiv_facts n_nonneg pos.1).1
  · exact Int.le_refl 0

theorem available_mul_le (values : valuesInput v mu) (n_nonneg : 0 ≤ n) (_ : 0 ≤ k) (j : Int) :
    available n k v mu j * v⟦j⟧ ≤ n := by
  unfold available
  split
  next usable =>
    have pos := values_pos values j usable.1.1 usable.1.2
    have facts := tdiv_facts n_nonneg pos.1
    have bound : min (min mu⟦j⟧ k) (n.tdiv v⟦j⟧) * v⟦j⟧ ≤ n.tdiv v⟦j⟧ * v⟦j⟧ :=
      Int.mul_le_mul_of_nonneg_right (Int.min_le_right _ _) (Int.le_of_lt pos.1)
    have comm : n.tdiv v⟦j⟧ * v⟦j⟧ = v⟦j⟧ * n.tdiv v⟦j⟧ := Int.mul_comm _ _
    generalize n.tdiv v⟦j⟧ = d at *
    generalize n.tmod v⟦j⟧ = e at *
    lia
  · lia

theorem availablePrefix_zero (n k : Int) (v mu : List Int) : availablePrefix n k v mu 0 = 0 := by
  simp [availablePrefix, irange_empty]

theorem availablePrefix_succ (n k : Int) (v mu : List Int) (j : Nat) :
    availablePrefix n k v mu (j + 1) =
      availablePrefix n k v mu j + available n k v mu ((j : Int) + 1) * v⟦(j : Int) + 1⟧ := by
  unfold availablePrefix
  rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by lia, irange_snoc (by lia)]
  simp [List.sum_append]

theorem availablePrefix_mono (values : valuesInput v mu) (n_nonneg : 0 ≤ n) (k_nonneg : 0 ≤ k) (j m : Nat)
    (below : j ≤ m) : availablePrefix n k v mu j ≤ availablePrefix n k v mu m := by
  induction m with
  | zero =>
    have : j = 0 := by lia
    subst this
    exact Int.le_refl _
  | succ m ih =>
    by_cases same : j = m + 1
    · subst same
      exact Int.le_refl _
    · have step := ih (by lia)
      rw [availablePrefix_succ]
      have term : 0 ≤ available n k v mu ((m : Int) + 1) * v⟦(m : Int) + 1⟧ := by
        by_cases inside : (m : Int) + 1 ≤ v.length
        · exact Int.mul_nonneg (available_nonneg values n_nonneg k_nonneg _)
            (Int.le_of_lt (values_pos values _ (by lia) inside).1)
        · have zero : available n k v mu ((m : Int) + 1) = 0 := by
            unfold available
            rw [ite_eq_right (fun h => inside h.1.2)]
          rw [zero]
          lia
      lia

theorem availablePrefix_le (values : valuesInput v mu) (n_nonneg : 0 ≤ n) (k_nonneg : 0 ≤ k) (j : Nat)
    (inside : j ≤ v.length) : availablePrefix n k v mu j ≤ availableSum n k v mu :=
  availablePrefix_mono values n_nonneg k_nonneg j v.length inside

theorem Input.levels (I : Input n k v mu r C) : Levels v C r where
  w_pos := fun l low high => (values_pos I.values l (by lia) (by have := I.r_le; lia)).1
  w_inc := fun l low high =>
    I.values.2.1 l (mem_irange.mpr ⟨by lia, by have := I.r_le; lia⟩)
  C_zero := I.C_zero
  cap_nonneg := fun l low high => by
    rw [I.caps l low high]
    exact available_nonneg I.values I.n_nonneg I.k_nonneg _

theorem Input.cap_eq (I : Input n k v mu r C) (j : Nat) (low : 1 ≤ j) (high : j ≤ r) :
    cap C j = min (min mu⟦(j : Int)⟧ k) (n.tdiv v⟦(j : Int)⟧) := by
  rw [I.caps j low high]
  exact available_eq I.values j (by lia) (by have := I.r_le; lia) (I.small j (by lia) (by lia))

theorem Input.cap_pos (I : Input n k v mu r C) (positive : 0 < k) (j : Nat) (low : 1 ≤ j) (high : j ≤ r) :
    1 ≤ cap C j := by
  rw [I.cap_eq j low high]
  have pos := values_pos I.values j (by lia) (by have := I.r_le; lia)
  have small := I.small j (by lia) (by lia)
  have facts := tdiv_facts I.n_nonneg pos.1
  have one : 1 ≤ n.tdiv v⟦(j : Int)⟧ := by
    apply Int.not_lt.mp
    intro h
    have zero : n.tdiv v⟦(j : Int)⟧ = 0 := by lia
    rw [zero] at facts
    lia
  exact le_min3 (by lia) (by lia) one

theorem Input.cap_mul_le (I : Input n k v mu r C) (j : Nat) (low : 1 ≤ j) (high : j ≤ r) :
    cap C j * v⟦(j : Int)⟧ ≤ n := by
  rw [I.caps j low high]
  exact available_mul_le I.values I.n_nonneg I.k_nonneg _

theorem Input.sums_eq (I : Input n k v mu r C) (T : SumTable v C r sums) (j : Nat) (high : j ≤ r) :
    sums⟦(j : Int) + 1⟧ = availablePrefix n k v mu j := by
  induction j with
  | zero => simpa [availablePrefix_zero] using T.1
  | succ j ih =>
    have step := T.2 (j + 1) (by lia) high
    have caps := I.caps (j + 1) (by lia) high
    rw [availablePrefix_succ, ← ih (by lia)]
    rw [show ((j + 1 : Nat) : Int) = (j : Int) + 1 by lia] at step caps ⊢
    rw [← caps]
    exact step

theorem idx_nat {α : Type} [Inhabited α] {xs : List α} {i : Nat} (h : i < xs.length) :
    xs⟦(i : Int) + 1⟧ = xs[i] := by
  unfold idx
  simp [List.getD_eq_getElem?_getD, h]

theorem sum_replicate_int (a : Nat) (x : Int) : (List.replicate a x).sum = (a : Int) * x := by
  induction a with
  | zero => simp
  | succ a ih =>
    rw [List.replicate_succ, List.sum_cons, ih, show ((a + 1 : Nat) : Int) = (a : Int) + 1 by lia, Int.add_mul]
    lia

theorem increasing_of_steps {w : List Int} {m : Nat}
    (step : ∀ l : Nat, 1 ≤ l → l < m → w⟦(l : Int)⟧ < w⟦(l : Int) + 1⟧) {a b : Nat} (positive : 1 ≤ a)
    (below : a < b) (level : b ≤ m) : w⟦(a : Int)⟧ < w⟦(b : Int)⟧ := by
  induction b with
  | zero => lia
  | succ b ih =>
    have next := step b (by lia) (by lia)
    rw [show ((b + 1 : Nat) : Int) = (b : Int) + 1 by lia]
    by_cases same : a = b
    · subst same
      exact next
    · have := ih (by lia) (by lia)
      lia

theorem w_strict {w : List Int} (D : Levels w C r) {a b : Nat} (positive : 1 ≤ a) (below : a < b) (level : b ≤ r) :
    w⟦(a : Int)⟧ < w⟦(b : Int)⟧ :=
  increasing_of_steps D.w_inc positive below level

theorem split_top {p : List Int} {W : Int} (sorted : p.Pairwise (· ≥ ·)) (top : ∀ x ∈ p, x ≤ W) :
    ∃ (a : Nat) (q : List Int), p = List.replicate a W ++ q ∧ ∀ x ∈ q, x < W := by
  induction p with
  | nil => exact ⟨0, [], rfl, by simp⟩
  | cons x p ih =>
    rw [List.pairwise_cons] at sorted
    by_cases same : x = W
    · obtain ⟨a, q, rfl, small⟩ := ih sorted.2 (fun y member => top y (List.mem_cons_of_mem _ member))
      exact ⟨a + 1, q, by simp [same, List.replicate_succ], small⟩
    · refine ⟨0, x :: p, rfl, ?_⟩
      intro y member
      have first := top x List.mem_cons_self
      rcases List.mem_cons.mp member with rfl | member
      · lia
      · have := sorted.1 y member
        lia

structure Shape (w C : List Int) (l : Nat) (t s : Int) (p : List Int) : Prop where
  length : (p.length : Int) = t
  sum : p.sum = s
  sorted : p.Pairwise (· ≥ ·)
  entries : ∀ x ∈ p, ∃ j : Nat, 1 ≤ j ∧ j ≤ l ∧ x = w⟦(j : Int)⟧
  counts : ∀ j : Nat, 1 ≤ j → j ≤ l → ((p.count w⟦(j : Int)⟧ : Nat) : Int) ≤ cap C j

theorem mem_Lst_succ {w : List Int} (l : Nat) (t s : Int) (p : List Int) :
    p ∈ Lst w C (l + 1) t s ↔ ∃ a : Nat, a ≤ (min (cap C (l + 1)) t).toNat ∧
      ∃ q ∈ Lst w C l (t - (a : Int)) (s - (a : Int) * w⟦((l + 1 : Nat) : Int)⟧),
        p = List.replicate a w⟦((l + 1 : Nat) : Int)⟧ ++ q := by
  simp only [Lst, List.mem_flatMap, List.mem_reverse, List.mem_range, List.mem_map]
  constructor
  · rintro ⟨a, bound, q, member, rfl⟩
    exact ⟨a, by lia, q, member, rfl⟩
  · rintro ⟨a, bound, q, member, rfl⟩
    exact ⟨a, by lia, q, member, rfl⟩

theorem mem_Lst {w : List Int} (D : Levels w C r) (l : Nat) (level : l ≤ r) (t s : Int) (p : List Int) :
    p ∈ Lst w C l t s ↔ Shape w C l t s p := by
  induction l generalizing t s p with
  | zero =>
    constructor
    · intro member
      simp only [Lst] at member
      split at member
      next zero =>
        rw [List.mem_singleton] at member
        subst member
        exact ⟨by simp [zero.1], by simp [zero.2], List.Pairwise.nil, by simp, by intro j low high; lia⟩
      · simp at member
    · intro S
      cases p with
      | nil =>
        have length := S.length
        have sum := S.sum
        simp at length sum
        simp [Lst, ← length, ← sum]
      | cons x p =>
        obtain ⟨j, low, high, _⟩ := S.entries x List.mem_cons_self
        lia
  | succ l ih =>
    rw [mem_Lst_succ]
    generalize top : w⟦((l + 1 : Nat) : Int)⟧ = W
    have below : ∀ j : Nat, 1 ≤ j → j ≤ l → w⟦(j : Int)⟧ < W := fun j low high =>
      top ▸ w_strict D low (by lia) level
    constructor
    · rintro ⟨a, bound, q, member, rfl⟩
      have S := (ih (by lia) _ _ q).mp member
      have small : ∀ x ∈ q, x < W := by
        intro x inside
        obtain ⟨j, low, high, rfl⟩ := S.entries x inside
        exact below j low high
      have absent : q.count W = 0 := List.count_eq_zero.mpr fun inside => by
        have := small W inside
        lia
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · have := S.length
        simp only [List.length_append, List.length_replicate]
        lia
      · have := S.sum
        rw [List.sum_append, sum_replicate_int]
        lia
      · refine List.pairwise_append.mpr ⟨List.pairwise_replicate.mpr (Or.inr (Int.le_refl _)), S.sorted, ?_⟩
        intro x left y right
        rw [List.eq_of_mem_replicate left]
        exact Int.le_of_lt (small y right)
      · intro x inside
        rcases List.mem_append.mp inside with left | right
        · exact ⟨l + 1, by lia, by lia, by rw [List.eq_of_mem_replicate left, top]⟩
        · obtain ⟨j, low, high, value⟩ := S.entries x right
          exact ⟨j, low, by lia, value⟩
      · intro j low high
        by_cases last : j = l + 1
        · subst last
          rw [top, List.count_append, absent, List.count_replicate_self]
          have nonneg := D.cap_nonneg (l + 1) (by lia) level
          have left : min (cap C (l + 1)) t ≤ cap C (l + 1) := Int.min_le_left _ _
          generalize min (cap C (l + 1)) t = m at *
          lia
        · have differs := below j low (by lia)
          have none : (List.replicate a W).count w⟦(j : Int)⟧ = 0 :=
            List.count_eq_zero.mpr fun inside => by
              have := List.eq_of_mem_replicate inside
              lia
          rw [List.count_append, none]
          have := S.counts j low (by lia)
          lia
    · intro S
      have bounded : ∀ x ∈ p, x ≤ W := by
        intro x inside
        obtain ⟨j, low, high, rfl⟩ := S.entries x inside
        by_cases last : j = l + 1
        · subst last
          rw [top]
          exact Int.le_refl _
        · exact Int.le_of_lt (below j low (by lia))
      obtain ⟨a, q, rfl, small⟩ := split_top S.sorted bounded
      have absent : q.count W = 0 := List.count_eq_zero.mpr fun inside => by
        have := small W inside
        lia
      have length := S.length
      have sum := S.sum
      have count := S.counts (l + 1) (by lia) (by lia)
      rw [top, List.count_append, absent, List.count_replicate_self] at count
      rw [List.sum_append, sum_replicate_int] at sum
      simp only [List.length_append, List.length_replicate] at length
      refine ⟨a, ?_, q, (ih (by lia) _ _ q).mpr ⟨?_, ?_, ?_, ?_, ?_⟩, rfl⟩
      · have both : (a : Int) ≤ min (cap C (l + 1)) t := Int.le_min.mpr ⟨by lia, by lia⟩
        generalize min (cap C (l + 1)) t = m at *
        lia
      · lia
      · lia
      · exact (List.pairwise_append.mp S.sorted).2.1
      · intro x inside
        obtain ⟨j, low, high, value⟩ := S.entries x (List.mem_append_right _ inside)
        refine ⟨j, low, ?_, value⟩
        by_cases last : j = l + 1
        · subst last
          have := small x inside
          rw [top] at value
          lia
        · lia
      · intro j low high
        have := S.counts j low (by lia)
        rw [List.count_append] at this
        lia

theorem occurrences_eq (p : List Int) (x : Int) :
    Specs.occurrences p x = (p.count x : Nat) := by
  unfold Specs.occurrences
  rw [map_eachindex p (fun y => if y = x then (1 : Int) else 0)]
  induction p with
  | nil => simp
  | cons y p ih =>
    rw [List.map_cons, List.sum_cons, ih, List.count_cons]
    by_cases same : y = x <;> simp [same] <;> lia

theorem sorted_iff (p : List Int) :
    p.Pairwise (· ≥ ·) ↔ ∀ i : Int, 1 ≤ i → i + 1 ≤ p.length → p⟦i⟧ ≥ p⟦i + 1⟧ := by
  constructor
  · intro sorted i low high
    obtain ⟨m, rfl⟩ : ∃ m : Nat, i = (m : Int) + 1 := ⟨(i - 1).toNat, by lia⟩
    have first := idx_nat (xs := p) (i := m) (by lia)
    have second := idx_nat (xs := p) (i := m + 1) (by lia)
    rw [show ((m + 1 : Nat) : Int) = (m : Int) + 1 by lia] at second
    rw [first, second]
    exact List.pairwise_iff_getElem.mp sorted m (m + 1) (by lia) (by lia) (by lia)
  · intro adjacent
    have key : ∀ (d i : Nat) (h : i + d + 1 < p.length), p[i] ≥ p[i + d + 1] := by
      intro d
      induction d with
      | zero =>
        intro i h
        have step := adjacent ((i : Int) + 1) (by lia) (by lia)
        have first := idx_nat (xs := p) (i := i) (by lia)
        have second := idx_nat (xs := p) (i := i + 1) (by lia)
        rw [show ((i + 1 : Nat) : Int) = (i : Int) + 1 by lia] at second
        rw [first, second] at step
        exact step
      | succ d ih =>
        intro i h
        have earlier := ih i (by lia)
        have step := adjacent ((i + d + 1 : Nat) + 1) (by lia) (by lia)
        have first := idx_nat (xs := p) (i := i + d + 1) (by lia)
        have second := idx_nat (xs := p) (i := i + d + 1 + 1) (by lia)
        rw [show ((i + d + 1 + 1 : Nat) : Int) = ((i + d + 1 : Nat) : Int) + 1 by lia] at second
        rw [first, second] at step
        exact Int.le_trans step earlier
    rw [List.pairwise_iff_getElem]
    intro i j hi hj lt
    obtain ⟨d, rfl⟩ : ∃ d, j = i + d + 1 := ⟨j - i - 1, by lia⟩
    exact key d i hj

structure Good (n k : Int) (v mu : List Int) (p : List Int) : Prop where
  length : (p.length : Int) = k
  sum : p.sum = n
  sorted : p.Pairwise (· ≥ ·)
  entries : ∀ x ∈ p, ∃ j : Int, 1 ≤ j ∧ j ≤ v.length ∧ v⟦j⟧ = x
  counts : ∀ j : Int, 1 ≤ j → j ≤ v.length → ((p.count v⟦j⟧ : Nat) : Int) ≤ mu⟦j⟧

theorem mem_iff_idx (v : List Int) (x : Int) : x ∈ v ↔ ∃ j : Int, 1 ≤ j ∧ j ≤ v.length ∧ v⟦j⟧ = x := by
  constructor
  · intro member
    obtain ⟨m, bound, rfl⟩ := List.mem_iff_getElem.mp member
    exact ⟨(m : Int) + 1, by lia, by lia, idx_nat bound⟩
  · rintro ⟨j, low, high, rfl⟩
    exact idx_mem low high

theorem good_iff (same : (mu.length : Int) = v.length) (p : List Int) :
    isPartition p n k v mu = true ↔ Good n k v mu p := by
  unfold isPartition
  rw [decide_eq_true_iff]
  constructor
  · rintro ⟨length, sum, sorted, entries, counts⟩
    refine ⟨length, sum, ?_, ?_, ?_⟩
    · rw [sorted_iff]
      intro i low high
      exact sorted i (mem_irange.mpr ⟨low, by lia⟩)
    · intro x member
      obtain ⟨m, bound, rfl⟩ := List.mem_iff_getElem.mp member
      have listed := entries ((m : Int) + 1) (mem_irange.mpr ⟨by lia, by lia⟩)
      rw [idx_nat bound] at listed
      exact (mem_iff_idx v _).mp listed
    · intro j low high
      have := (counts j (mem_irange.mpr ⟨low, high⟩)).2
      rw [occurrences_eq] at this
      exact this
  · intro G
    refine ⟨G.length, G.sum, ?_, ?_, ?_⟩
    · intro i member
      rw [mem_irange] at member
      have length := G.length
      exact (sorted_iff p).mp G.sorted i (by lia) (by lia)
    · intro i member
      rw [mem_irange] at member
      exact (mem_iff_idx v _).mpr (G.entries p⟦i⟧ (idx_mem (by lia) (by lia)))
    · intro j member
      rw [mem_irange] at member
      rw [occurrences_eq]
      exact ⟨⟨by lia, by lia⟩, G.counts j member.1 member.2⟩

theorem partition_ok (same : (mu.length : Int) = v.length) (p : List Int) :
    Specs.is_partition.value.ok p n k v mu := by
  intro length _ _ _ j member _
  have := mem_irange.mp member
  lia

theorem sum_nonneg_of {p : List Int} (nonneg : ∀ x ∈ p, 0 ≤ x) : 0 ≤ p.sum := by
  induction p with
  | nil => simp
  | cons y p ih =>
    have := nonneg y List.mem_cons_self
    have := ih fun x member => nonneg x (List.mem_cons_of_mem _ member)
    rw [List.sum_cons]
    lia

theorem le_sum_of_mem {p : List Int} (nonneg : ∀ x ∈ p, 0 ≤ x) {x : Int} (member : x ∈ p) : x ≤ p.sum := by
  induction p with
  | nil => simp at member
  | cons y p ih =>
    have first := nonneg y List.mem_cons_self
    have rest := sum_nonneg_of fun x member => nonneg x (List.mem_cons_of_mem _ member)
    rw [List.sum_cons]
    rcases List.mem_cons.mp member with rfl | member
    · lia
    · have := ih (fun x member => nonneg x (List.mem_cons_of_mem _ member)) member
      lia

theorem count_mul_le_sum {p : List Int} (nonneg : ∀ x ∈ p, 0 ≤ x) (x : Int) :
    ((p.count x : Nat) : Int) * x ≤ p.sum := by
  induction p with
  | nil => simp
  | cons y p ih =>
    have first := nonneg y List.mem_cons_self
    have rest := ih fun x member => nonneg x (List.mem_cons_of_mem _ member)
    rw [List.sum_cons, List.count_cons]
    by_cases same : y = x
    · subst same
      simp only [beq_self_eq_true, ite_true]
      rw [show ((p.count y + 1 : Nat) : Int) = (p.count y : Int) + 1 by lia, Int.add_mul]
      lia
    · simp only [beq_iff_eq, same, ite_false, Nat.add_zero]
      lia

theorem Good.digits (values : valuesInput v mu) {p : List Int} (G : Good n k v mu p) :
    ∀ x ∈ p, 0 ≤ x ∧ x ≤ n := by
  have positive : ∀ x ∈ p, 0 ≤ x := by
    intro x member
    obtain ⟨j, low, high, rfl⟩ := G.entries x member
    exact Int.le_of_lt (values_pos values j low high).1
  intro x member
  have := le_sum_of_mem positive member
  rw [G.sum] at this
  exact ⟨positive x member, this⟩

theorem Input.good_iff (I : Input n k v mu r C) (p : List Int) : p ∈ Lst v C r k n ↔ Good n k v mu p := by
  have step : ∀ l : Nat, 1 ≤ l → l < v.length → v⟦(l : Int)⟧ < v⟦(l : Int) + 1⟧ := fun l low high =>
    I.values.2.1 l (mem_irange.mpr ⟨by lia, by lia⟩)
  have inside := I.r_le
  constructor
  · intro member
    have S := (mem_Lst I.levels r (Nat.le_refl r) k n p).mp member
    refine ⟨S.length, S.sum, S.sorted, ?_, ?_⟩
    · intro x member
      obtain ⟨j, low, high, rfl⟩ := S.entries x member
      exact ⟨j, by lia, by lia, rfl⟩
    · intro j low high
      obtain ⟨m, rfl⟩ : ∃ m : Nat, j = m := ⟨j.toNat, by lia⟩
      by_cases level : m ≤ r
      · have count := S.counts m (by lia) level
        rw [I.cap_eq m (by lia) level] at count
        exact Int.le_trans count (Int.le_trans (Int.min_le_left _ _) (Int.min_le_left _ _))
      · have zero : p.count v⟦(m : Int)⟧ = 0 := List.count_eq_zero.mpr fun member => by
          obtain ⟨j, low', high', value⟩ := S.entries _ member
          have := increasing_of_steps step low' (by lia : j < m) (by lia : m ≤ v.length)
          lia
        rw [zero]
        have := (values_pos I.values m low high).2
        lia
  · intro G
    have digits := G.digits I.values
    refine (mem_Lst I.levels r (Nat.le_refl r) k n p).mpr ⟨G.length, G.sum, G.sorted, ?_, ?_⟩
    · intro x member
      have bound := (digits x member).2
      obtain ⟨j, low, high, rfl⟩ := G.entries x member
      have level : j ≤ r := Int.not_lt.mp fun above => by
        have := I.large j above high
        lia
      exact ⟨j.toNat, by lia, by lia, by rw [show ((j.toNat : Nat) : Int) = j by lia]⟩
    · intro j low high
      have positive := (values_pos I.values j (by lia) (by lia)).1
      rw [I.cap_eq j low high]
      refine le_min3 (G.counts j (by lia) (by lia)) ?_ ?_
      · have := List.count_le_length (a := v⟦(j : Int)⟧) (l := p)
        have := G.length
        lia
      · rw [Int.tdiv_eq_ediv_of_nonneg I.n_nonneg]
        apply Int.le_ediv_of_mul_le positive
        have := count_mul_le_sum (fun x member => (digits x member).1) v⟦(j : Int)⟧
        rw [G.sum] at this
        exact this

theorem sum_map_le (l : List Int) (f : Int → Int) (c : Int) (bound : ∀ x ∈ l, f x ≤ c) :
    (l.map f).sum ≤ l.length * c := by
  induction l with
  | nil => simp
  | cons y l ih =>
    have first := bound y List.mem_cons_self
    have rest := ih fun x member => bound x (List.mem_cons_of_mem _ member)
    rw [List.map_cons, List.sum_cons, List.length_cons, Int.natCast_add, Int.add_mul]
    lia

theorem availableSum_le (values : valuesInput v mu) (n_nonneg : 0 ≤ n) (k_nonneg : 0 ≤ k) :
    availableSum n k v mu ≤ n * v.length := by
  unfold availableSum
  have bound := sum_map_le (irange 1 (v.length : Int)) (fun j => available n k v mu j * v⟦j⟧) n
    fun j _ => available_mul_le values n_nonneg k_nonneg j
  have length : (irange 1 (v.length : Int)).length = v.length := by simp [irange]
  rw [length, Int.mul_comm] at bound
  exact bound

end Partitions
