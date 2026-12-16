/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Model.Contract

namespace Vjl

abbrev iset (xs : List α) (i : Int) (v : α) : List α := xs.set (i - 1).toNat v

notation:max xs "⟦" i " ↦ " v "⟧" => iset xs i v

section Read

variable {α β : Type} [Inhabited α]

theorem idx_eq_getElem {xs : List α} {i : Int} (h1 : 1 ≤ i) (h2 : i ≤ xs.length) :
    xs⟦i⟧ = xs[(i - 1).toNat]'(by lia) := by
  unfold idx
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (show (i - 1).toNat < xs.length by lia)]
  rfl

theorem idx_succ_getElem (xs : List α) {k : Nat} (h : k < xs.length) :
    xs⟦(k : Int) + 1⟧ = xs[k] := by
  simp [idx, List.getD_eq_getElem?_getD, h]

theorem idx_mem {xs : List α} {i : Int} (h1 : 1 ≤ i) (h2 : i ≤ xs.length) : xs⟦i⟧ ∈ xs := by
  rw [idx_eq_getElem h1 h2]
  exact List.getElem_mem _

theorem forall_idx {xs : List α} {i : Int} {p : α → Prop}
    (h : ∀ x ∈ xs, p x) (lo : 1 ≤ i) (hi : i ≤ xs.length) : p xs⟦i⟧ :=
  h _ (idx_mem lo hi)

theorem inRange_idx {t : IntTy} {xs : List Int} (H : ∀ x ∈ xs, t.InRange x) {i : Int}
    (h1 : 1 ≤ i) (h2 : i ≤ xs.length) : t.InRange xs⟦i⟧ :=
  forall_idx H h1 h2

@[simp] theorem idx_map [Inhabited β] (f : α → β) {xs : List α} {i : Int} (h1 : 1 ≤ i)
    (h2 : i ≤ xs.length) : (xs.map f)⟦i⟧ = f xs⟦i⟧ := by
  rw [idx_eq_getElem h1 (by simpa using h2), idx_eq_getElem h1 h2, List.getElem_map]

theorem idx_reverse {xs : List α} {i : Int} (h1 : 1 ≤ i) (h2 : i ≤ xs.length) :
    xs.reverse⟦i⟧ = xs⟦xs.length + 1 - i⟧ := by
  rw [idx_eq_getElem h1 (by simpa using h2), idx_eq_getElem (by lia) (by lia), List.getElem_reverse]
  congr 1
  lia

theorem idx_replicate_zero (n : Nat) (i : Int) : (List.replicate n (0 : Int))⟦i⟧ = 0 := by
  simp only [idx, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

theorem idx_append_left (l m : List α) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ l.length) :
    (l ++ m)⟦k⟧ = l⟦k⟧ := by
  simp only [idx, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_left (by lia)]

theorem idx_append_right (l m : List α) (k : Int) (h : l.length < k) :
    (l ++ m)⟦k⟧ = m⟦k - l.length⟧ := by
  simp only [idx, List.getD_eq_getElem?_getD]
  rw [List.getElem?_append_right (by lia)]
  congr 2
  lia

theorem list_ext_idx {xs ys : List α} (hl : xs.length = ys.length)
    (h : ∀ k : Int, 1 ≤ k → k ≤ xs.length → xs⟦k⟧ = ys⟦k⟧) : xs = ys := by
  apply List.ext_getElem hl
  intro m h1 h2
  have := h ((m : Int) + 1) (by lia) (by lia)
  rwa [idx_succ_getElem _ h1, idx_succ_getElem _ h2] at this

theorem take_succ_idx (l : List α) (k : Int) (h0 : 0 ≤ k) (h1 : k < l.length) :
    l.take (k + 1).toNat = l.take k.toNat ++ [l⟦k + 1⟧] := by
  rw [show (k + 1).toNat = k.toNat + 1 by lia, List.take_add_one, List.getElem?_eq_getElem (by lia),
    idx_eq_getElem (by lia) (by lia)]
  simp

theorem idx_take (xs : List α) (n : Nat) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ n) : (xs.take n)⟦k⟧ = xs⟦k⟧ := by
  simp only [idx, List.getD_eq_getElem?_getD, List.getElem?_take]
  rw [ite_eq_left (by lia)]

theorem idx_drop (xs : List α) (n : Nat) (k : Int) (h1 : 1 ≤ k) : (xs.drop n)⟦k⟧ = xs⟦n + k⟧ := by
  simp only [idx, List.getD_eq_getElem?_getD, List.getElem?_drop]
  rw [show n + (k - 1).toNat = ((n : Int) + k - 1).toNat by lia]

theorem idx_replicate (n : Nat) (v : α) {k : Int} (h1 : 1 ≤ k) (h2 : k ≤ n) : (List.replicate n v)⟦k⟧ = v := by
  simp only [idx, List.getD_eq_getElem?_getD, List.getElem?_replicate]
  rw [ite_eq_left (by lia)]
  rfl

theorem mem_iff_idx (xs : List α) (x : α) : x ∈ xs ↔ ∃ k : Int, 1 ≤ k ∧ k ≤ xs.length ∧ xs⟦k⟧ = x := by
  constructor
  · intro h
    obtain ⟨m, hm, rfl⟩ := List.mem_iff_getElem.mp h
    exact ⟨(m : Int) + 1, by lia, by lia, idx_succ_getElem xs hm⟩
  · rintro ⟨k, h1, h2, rfl⟩
    exact idx_mem h1 h2

theorem forall_idx_default {xs : List α} {p : α → Prop} (h : ∀ x ∈ xs, p x) (hd : p default) (k : Int) :
    p xs⟦k⟧ := by
  unfold idx
  rw [List.getD_eq_getElem?_getD]
  cases e : xs[(k - 1).toNat]? with
  | none => exact hd
  | some x => exact h x (List.mem_of_getElem? e)

theorem take_ext_idx {xs ys : List α} {n : Int} (hx : n ≤ xs.length) (hy : n ≤ ys.length)
    (h : ∀ k : Int, 1 ≤ k → k ≤ n → xs⟦k⟧ = ys⟦k⟧) : xs.take n.toNat = ys.take n.toNat := by
  apply list_ext_idx
  · simp only [List.length_take]
    lia
  · intro k h1 h2
    simp only [List.length_take] at h2
    rw [idx_take _ _ _ h1 (by lia), idx_take _ _ _ h1 (by lia)]
    exact h k h1 (by lia)

theorem idx_slice (l : List α) {a b k : Int} (ha : 1 ≤ a) (h1 : 1 ≤ k) (h2 : k ≤ b - a + 1) :
    (slice l a b)⟦k⟧ = l⟦a + k - 1⟧ := by
  unfold slice
  rw [idx_take _ _ _ h1 (by lia), idx_drop _ _ _ h1]
  congr 1
  lia

end Read

section Prefix

variable {α : Type}

theorem length_take_toNat (xs : List α) (n : Int) (h0 : 0 ≤ n) (h1 : n ≤ xs.length) :
    ((xs.take n.toNat).length : Int) = n := by
  rw [List.length_take, Nat.min_eq_left (by lia)]
  lia

theorem slice_one (l : List α) (n : Int) : slice l 1 n = l.take n.toNat := by
  unfold slice
  rw [show ((1 : Int) - 1).toNat = 0 from rfl, List.drop_zero, Int.sub_add_cancel]

theorem getD_set_ne (xs : List α) {m k : Nat} (x d : α) (h : m ≠ k) : (xs.set m x).getD k d = xs.getD k d := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_ne h]

theorem getD_set_self (xs : List α) {m : Nat} (x d : α) (h : m < xs.length) : (xs.set m x).getD m d = x := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_set_self h, Option.getD_some]

end Prefix

section Write

variable {α : Type}

@[simp] theorem iset_one (xs : List α) (v : α) : xs⟦1 ↦ v⟧ = xs.set 0 v := rfl

theorem iset_add_one (xs : List α) (k : Int) (v : α) : xs⟦k + 1 ↦ v⟧ = xs.set k.toNat v := by
  rw [iset, Int.add_sub_cancel]

theorem idx_iset [Inhabited α] {xs : List α} {i j : Int} {v : α} (hi : 1 ≤ i) (hi' : i ≤ xs.length)
    (hj : 1 ≤ j) : xs⟦i ↦ v⟧⟦j⟧ = if j = i then v else xs⟦j⟧ := by
  unfold idx
  rw [List.getD_eq_getElem?_getD, List.getElem?_set, List.getD_eq_getElem?_getD]
  by_cases h : j = i
  · subst h
    rw [ite_eq_left rfl, ite_eq_left rfl, ite_eq_left (by lia)]
    rfl
  · rw [ite_eq_right (by lia), ite_eq_right h]

@[simp] theorem idx_iset_self [Inhabited α] {xs : List α} {i : Int} {v : α} (h1 : 1 ≤ i)
    (h2 : i ≤ xs.length) : xs⟦i ↦ v⟧⟦i⟧ = v := by
  rw [idx_iset h1 h2 h1, ite_eq_left rfl]

@[simp] theorem idx_iset_ne [Inhabited α] {xs : List α} {i j : Int} {v : α} (hi : 1 ≤ i) (hj : 1 ≤ j)
    (h : j ≠ i) : xs⟦i ↦ v⟧⟦j⟧ = xs⟦j⟧ := by
  unfold idx
  rw [List.getD_eq_getElem?_getD, List.getElem?_set_ne (show (i - 1).toNat ≠ (j - 1).toNat by lia),
    List.getD_eq_getElem?_getD]

theorem length_iset (xs : List α) (i : Int) (v : α) : (xs⟦i ↦ v⟧).length = xs.length :=
  List.length_set

theorem take_iset_of_lt (xs : List α) (n : Nat) (i : Int) (v : α) (h : (n : Int) < i) :
    (xs⟦i ↦ v⟧).take n = xs.take n :=
  List.take_set_of_le (by lia)

theorem drop_iset_of_le (xs : List α) (n : Nat) (i : Int) (v : α) (h1 : 1 ≤ i) (h2 : i ≤ n) :
    (xs⟦i ↦ v⟧).drop n = xs.drop n :=
  List.drop_set_of_lt (by lia)

theorem take_iset_self (xs : List α) (i : Int) (v : α) (h1 : 1 ≤ i) (h2 : i ≤ xs.length) :
    (xs⟦i ↦ v⟧).take i.toNat = xs.take (i - 1).toNat ++ [v] := by
  rw [show i.toNat = (i - 1).toNat + 1 by lia, List.take_add_one, List.take_set_of_le (Nat.le_refl _),
    List.getElem?_set_self (by lia)]
  rfl

end Write

section Range

@[simp] theorem mem_irange {x a b : Int} : x ∈ irange a b ↔ a ≤ x ∧ x ≤ b := by
  unfold irange
  simp only [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨k, hk, rfl⟩
    lia
  · intro h
    exact ⟨(x - a).toNat, by lia, by lia⟩

@[simp] theorem length_irange (a b : Int) : (irange a b).length = (b - a + 1).toNat := by
  simp [irange]

theorem idx_irange_map {α : Type} [Inhabited α] (f : Int → α) {a b k : Int} (h1 : a ≤ k) (h2 : k ≤ b) :
    ((irange a b).map f)⟦k - a + 1⟧ = f k := by
  simp only [irange, idx, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range (show (k - a + 1 - 1).toNat < (b - a + 1).toNat by lia)]
  simp only [Option.map_some, Option.getD_some]
  congr 1
  lia

theorem idx_map_irange {α : Type} [Inhabited α] (f : Int → α) {n k : Int} (h1 : 1 ≤ k) (h2 : k ≤ n) : ((irange 1 n).map f)⟦k⟧ = f k := by
  simpa using idx_irange_map f h1 h2

theorem length_map_irange {γ : Type} (f : Int → γ) {n : Int} (h : 0 ≤ n) : (((irange 1 n).map f).length : Int) = n := by
  simp only [List.length_map, length_irange]
  lia

theorem irange_empty {a b : Int} (h : b < a) : irange a b = [] := by
  simp [irange, show (b - a + 1).toNat = 0 by lia]

theorem irange_cons {a b : Int} (h : a ≤ b) : irange a b = a :: irange (a + 1) b := by
  unfold irange
  rw [show (b - a + 1).toNat = (b - (a + 1) + 1).toNat + 1 by lia, List.range_succ_eq_map]
  simp only [List.map_cons, List.map_map]
  congr 1
  · lia
  · exact List.map_congr_left fun k _ => by simp only [Function.comp]; lia

theorem irange_snoc {a b : Int} (h : a ≤ b + 1) : irange a (b + 1) = irange a b ++ [b + 1] := by
  unfold irange
  rw [show (b + 1 - a + 1).toNat = (b - a + 1).toNat + 1 by lia, List.range_succ, List.map_append]
  simp only [List.map_cons, List.map_nil]
  congr 2
  lia

theorem sum_irange_snoc (f : Int → Int) {a b : Int} (h : a ≤ b + 1) :
    ((irange a (b + 1)).map f).sum = ((irange a b).map f).sum + f (b + 1) := by
  rw [irange_snoc h, List.map_append, List.sum_append]
  simp

theorem irange_one_natCast (n : Nat) : irange 1 (n : Int) = (List.range n).map (fun k : Nat => (k : Int) + 1) := by
  unfold irange
  rw [show ((n : Int) - 1 + 1).toNat = n by lia]
  exact List.map_congr_left fun k _ => by lia

theorem map_eachindex {α β : Type} [Inhabited α] (xs : List α) (f : α → β) :
    (irange 1 xs.length).map (fun i => f xs⟦i⟧) = xs.map f := by
  rw [irange_one_natCast, List.map_map]
  refine List.ext_getElem (by simp) fun k h1 _ => ?_
  simp only [List.getElem_map, List.getElem_range, Function.comp]
  rw [idx_succ_getElem _ (by simpa using h1)]

theorem map_eachindex_self {α : Type} [Inhabited α] (xs : List α) :
    (irange 1 xs.length).map (fun i => xs⟦i⟧) = xs := by
  simpa using map_eachindex xs id

@[simp] theorem length_slice {α : Type} (l : List α) (a b : Int) :
    (slice l a b).length = min (b - a + 1).toNat (l.length - (a - 1).toNat) := by
  simp [slice]

theorem replicate_snoc {α : Type} (k : Int) (a : α) (hk : 0 ≤ k) :
    List.replicate (k + 1).toNat a = List.replicate k.toNat a ++ [a] := by
  rw [show (k + 1).toNat = k.toNat + 1 by lia, List.replicate_succ']

theorem map_irange_snoc {β : Type} (f : Int → β) {a b : Int} (h : a ≤ b + 1) :
    (irange a (b + 1)).map f = (irange a b).map f ++ [f (b + 1)] := by
  rw [irange_snoc h, List.map_append]
  rfl

theorem sum_replicate_int (n : Nat) (x : Int) : (List.replicate n x).sum = n * x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.sum_cons, ih, Int.natCast_add, Int.natCast_one, Int.add_mul, Int.one_mul,
      Int.add_comm]

theorem sum_map_eq_zero (l : List Int) (g : Int → Int) (h : ∀ x ∈ l, g x = 0) : (l.map g).sum = 0 := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.map_cons, List.sum_cons, h a List.mem_cons_self, ih (fun x hx => h x (List.mem_cons_of_mem _ hx))]
    rfl

theorem sum_irange_zero (g : Int → Int) {a b : Int} (zero : ∀ j, a ≤ j → j ≤ b → g j = 0) :
    ((irange a b).map g).sum = 0 :=
  sum_map_eq_zero _ g fun x hx => zero x (mem_irange.mp hx).1 (mem_irange.mp hx).2

theorem sum_irange_single (g : Int → Int) {a b k : Int} (hk : a ≤ k ∧ k ≤ b)
    (zero : ∀ j, a ≤ j → j ≤ b → j ≠ k → g j = 0) : ((irange a b).map g).sum = g k := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, b = a + n := ⟨(b - a).toNat, by lia⟩
  subst hn
  induction n generalizing a with
  | zero =>
    rw [irange_cons (by lia), irange_empty (by lia), List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
      Int.add_zero, show k = a by lia]
  | succ n ih =>
    rw [irange_cons (by lia), List.map_cons, List.sum_cons]
    by_cases h : k = a
    · subst h
      rw [sum_irange_zero g (fun j h1 h2 => zero j (by lia) (by lia) (by lia)), Int.add_zero]
    · rw [zero a (Int.le_refl a) (by lia) (Ne.symm h), Int.zero_add,
        show a + ((n + 1 : Nat) : Int) = (a + 1) + (n : Int) by lia]
      exact ih (by lia) (fun j h1 h2 h3 => zero j (by lia) (by lia) h3)

end Range

end Vjl
