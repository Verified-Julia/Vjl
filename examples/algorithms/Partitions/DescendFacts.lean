/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.DescendLoops

open Vjl Vjl.Logic

namespace Partitions

theorem floor_mono {top top' : Int} (g : List (Int × Int)) (order : top ≤ top') : floor top g ≤ floor top' g := by
  cases g with
  | nil => exact order
  | cons frame g =>
    obtain ⟨l, a⟩ := frame
    exact Int.le_refl _

theorem Desc_mono {K top top' : Int} {g : List (Int × Int)} (descending : Desc K top g) (order : top ≤ top') :
    Desc K top' g := by
  cases g with
  | nil => trivial
  | cons frame g =>
    obtain ⟨l, a⟩ := frame
    obtain ⟨level, below, count, bounded, rest⟩ := descending
    exact ⟨level, by lia, count, bounded, rest⟩

theorem Desc_append {K top top' : Int} {f g : List (Int × Int)} (first : Desc K top f) (second : Desc K top' g)
    (order : top' ≤ floor top f) : Desc K top (f ++ g) := by
  induction f generalizing top with
  | nil => exact Desc_mono second order
  | cons frame f ih =>
    obtain ⟨l, a⟩ := frame
    obtain ⟨level, below, count, bounded, rest⟩ := first
    exact ⟨level, below, count, bounded, ih rest order⟩

theorem length_le_used {K top : Int} {g : List (Int × Int)} (descending : Desc K top g) :
    (g.length : Int) ≤ used g := by
  induction g generalizing top with
  | nil => exact Int.le_refl _
  | cons frame g ih =>
    obtain ⟨l, a⟩ := frame
    obtain ⟨-, -, count, -, rest⟩ := descending
    have previous := ih rest
    simp only [used, List.length_cons]
    lia

theorem length_add_floor {K top : Int} {g : List (Int × Int)} (descending : Desc K top g) :
    (g.length : Int) + floor top g ≤ top := by
  induction g generalizing top with
  | nil => simp [floor]
  | cons frame g ih =>
    obtain ⟨l, a⟩ := frame
    obtain ⟨-, below, -, -, rest⟩ := descending
    have previous : (g.length : Int) + floor (l - 1) g ≤ l - 1 := ih rest
    have same : floor top ((l, a) :: g) = floor (l - 1) g := rfl
    simp only [List.length_cons]
    lia

theorem frames_length (lev cnt : List Int) (depth : Int) (nonnegative : 0 ≤ depth) (inside : depth ≤ lev.length)
    (same : cnt.length = lev.length) : ((frames lev cnt depth).length : Int) = depth := by
  simp only [frames, List.length_take, List.length_zip, same, Nat.min_self]
  rw [Nat.min_eq_left (by lia)]
  lia

theorem frames_push (lev cnt : List Int) (depth l a : Int) (nonnegative : 0 ≤ depth) (inside : depth < lev.length)
    (same : cnt.length = lev.length) :
    frames (lev.set (depth + 1 - 1).toNat l) (cnt.set (depth + 1 - 1).toNat a) (depth + 1) =
      frames lev cnt depth ++ [(l, a)] := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, depth = (n : Int) := ⟨depth.toNat, by lia⟩
  have first : ((n : Int) + 1 - 1).toNat = n := by lia
  have second : ((n : Int) + 1).toNat = n + 1 := by lia
  have third : (n : Int).toNat = n := by lia
  simp only [frames, first, second, third]
  have small : n < lev.length := by lia
  apply List.ext_getElem
  · simp only [List.length_take, List.length_zip, List.length_set, List.length_append, List.length_singleton, same,
      Nat.min_self]
    rw [Nat.min_eq_left (by lia), Nat.min_eq_left (by lia)]
  · intro i left right
    simp at left right
    simp [List.getElem_append, List.getElem_set]
    grind

theorem added_eq {old_lev old_cnt lev cnt : List Int} {depth depth' : Int} {g : List (Int × Int)}
    (split : frames lev cnt depth' = frames old_lev old_cnt depth ++ g) :
    added old_lev old_cnt lev cnt depth depth' = g := by
  simp [added, split]

theorem take_set_fill (x : List Int) (i : Int) (e : Int) (m : Nat) (positive : 1 ≤ i) (inside : i ≤ x.length) :
    (x.set (i - 1).toNat e).take i.toNat ++ List.replicate m e =
      x.take (i - 1).toNat ++ List.replicate (m + 1) e := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, i = (n : Int) + 1 := ⟨(i - 1).toNat, by lia⟩
  have first : ((n : Int) + 1 - 1).toNat = n := by lia
  have second : ((n : Int) + 1).toNat = n + 1 := by lia
  have small : n < x.length := by lia
  rw [first, second, List.take_succ_eq_append_getElem (by simpa using small), List.take_set_of_le (Nat.le_refl n)]
  simp [List.replicate_succ]

variable {w C sums ms : List Int} {capped K : Int}

theorem Tables.w_pos (T : Tables w C sums ms capped K) {l : Int} (positive : 1 ≤ l)
    (level : l ≤ (C.length : Int) - 1) : 0 < w⟦l⟧ := by
  have value := T.levels.w_pos l.toNat (by lia) (by lia)
  rw [Int.toNat_of_nonneg (by lia)] at value
  exact value

theorem Tables.C_lo (T : Tables w C sums ms capped K) {j : Int} (positive : 1 ≤ j) (inside : j ≤ C.length) :
    0 ≤ C⟦j⟧ := by
  have value := C_nonneg T.levels (l := (j - 1).toNat) (by lia)
  have same : (((j - 1).toNat : Nat) : Int) + 1 = j := by lia
  rw [same] at value
  exact value

theorem Tables.cap_lo (T : Tables w C sums ms capped K) {l : Int} (positive : 1 ≤ l)
    (level : l ≤ (C.length : Int) - 1) : 0 ≤ C⟦l + 1⟧ - C⟦l⟧ ∧ (0 < K → 1 ≤ C⟦l + 1⟧ - C⟦l⟧) := by
  have nonnegative := T.levels.cap_nonneg l.toNat (by lia) (by lia)
  have strict := fun parts : 0 < K => T.cap_pos parts l.toNat (by lia) (by lia)
  unfold cap at nonnegative strict
  rw [Int.toNat_of_nonneg (by lia)] at nonnegative strict
  exact ⟨nonnegative, strict⟩

theorem Tables.product (T : Tables w C sums ms capped K) {l c : Int} (positive : 1 ≤ l)
    (level : l ≤ (C.length : Int) - 1) (nonnegative : 0 ≤ c) (bounded : c ≤ C⟦l + 1⟧ - C⟦l⟧) :
    0 ≤ c * w⟦l⟧ ∧ c * w⟦l⟧ ≤ IntTy.i64.max := by
  have value := T.w_pos positive level
  have step := T.sumT.2 l.toNat (by lia) (by lia)
  unfold cap at step
  rw [Int.toNat_of_nonneg (by lia)] at step
  have before := sums_mono T.levels T.sumT 0 (l - 1).toNat (by lia) (by lia)
  have after := sums_mono T.levels T.sumT l.toNat (C.length - 1) (by lia) (by lia)
  have first : (((l - 1).toNat : Nat) : Int) + 1 = l := by lia
  have last : (((C.length - 1 : Nat) : Nat) : Int) + 1 = C.length := by have := T.C_len; lia
  rw [first] at before
  rw [Int.toNat_of_nonneg (by lia), last] at after
  have zero := T.sumT.1
  have fits := T.fits
  simp only [Int.natCast_zero, Int.zero_add] at before
  have lower := Int.mul_nonneg nonnegative (Int.le_of_lt value)
  have upper := Int.mul_le_mul_of_nonneg_right bounded (Int.le_of_lt value)
  constructor <;> lia

theorem Tables.ms_lo (T : Tables w C sums ms capped K) {j : Int} (positive : 1 ≤ j) (inside : j ≤ K + 1) :
    0 ≤ ms⟦j⟧ := by
  have all : ∀ n : Nat, (n : Int) ≤ K → 0 ≤ ms⟦(n : Int) + 1⟧ := by
    intro n
    induction n with
    | zero => simp [T.minT.zero]
    | succ n ih =>
      intro bounded
      obtain ⟨p, low, high, -, -, step⟩ := T.minT.step ((n : Int) + 1) (by lia) (by lia)
      have value := T.levels.w_pos p low high
      have previous := ih (by lia)
      push_cast
      lia
  have value := all (j - 1).toNat (by lia)
  have same : (((j - 1).toNat : Nat) : Int) + 1 = j := by lia
  rw [same] at value
  exact value

theorem Tables.skip (T : Tables w C sums ms capped K) {bound l t s : Int} (nonnegative : 0 ≤ l) (below : l ≤ bound)
    (level : bound ≤ (C.length : Int) - 1) (parts : 1 ≤ t) (bounded : t ≤ K)
    (stop : l = bound ∨ s - ms⟦t⟧ < w⟦l + 1⟧) : Lst w C bound.toNat t s = Lst w C l.toNat t s := by
  apply Lst_skip_to T.levels T.minT (by lia) (by lia) parts bounded
  intro j above inside
  rcases stop with same | large
  · lia
  · have order := w_mono T.levels (l' := l.toNat + 1) (l := j) (by lia) (by lia) (by lia)
    have same : ((l.toNat + 1 : Nat) : Int) = l + 1 := by lia
    rw [same] at order
    lia

theorem Lst_choices (w C : List Int) {l : Int} (t s : Int) (positive : 1 ≤ l) :
    Lst w C l.toNat t s = Below w C l.toNat ((min (C⟦l + 1⟧ - C⟦l⟧) t).toNat + 1) t s := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, l = ((n + 1 : Nat) : Int) := ⟨(l - 1).toNat, by lia⟩
  exact Lst_succ w C n t s

theorem Below_peel (w C : List Int) {l a : Int} (t s : Int) (level : 0 ≤ l) (nonnegative : 0 ≤ a) :
    Below w C l.toNat (a.toNat + 1) t s =
      (Lst w C (l - 1).toNat (t - a) (s - a * w⟦l⟧)).map (List.replicate a.toNat w⟦l⟧ ++ ·) ++
        Below w C l.toNat a.toNat t s := by
  have split := Below_succ w C l.toNat a.toNat t s
  have same : l.toNat - 1 = (l - 1).toNat := by lia
  rw [Int.toNat_of_nonneg nonnegative, Int.toNat_of_nonneg level, same] at split
  exact split

theorem Tables.low (T : Tables w C sums ms capped K) {l t s a m : Int} (positive : 1 ≤ l)
    (level : l ≤ (C.length : Int) - 1) (bounded : t ≤ K) (count : 1 ≤ a) (order : a ≤ m + 1)
    (capacity : t - a ≤ C⟦l⟧) (below : s - a * w⟦l⟧ < ms⟦t - a + 1⟧) :
    Below w C l.toNat (m.toNat + 1) t s = Below w C l.toNat ((a - 1).toNat + 1) t s := by
  have drop := Below_low T.levels T.minT (l := l.toNat) (t := t) (s := s) (by lia) (by lia) bounded a.toNat
    (by rw [Int.toNat_of_nonneg (by lia), Int.toNat_of_nonneg (by lia)]; exact capacity)
    (by rw [Int.toNat_of_nonneg (by lia), Int.toNat_of_nonneg (by lia)]; exact below) (m.toNat + 1)
  have same : min (m.toNat + 1) a.toNat = (a - 1).toNat + 1 := by
    rw [Nat.min_eq_right (by lia)]
    lia
  rw [same] at drop
  exact drop

theorem Tables.high (T : Tables w C sums ms capped K) {l t s b : Int} (positive : 1 ≤ l)
    (level : l ≤ (C.length : Int) - 1) (nonnegative : 0 ≤ b)
    (exceeds : C⟦l⟧ < t - b ∨ MaxS w C (l - 1).toNat (t - b) < s - b * w⟦l⟧) :
    Below w C l.toNat (b.toNat + 1) t s = [] := by
  have same : l.toNat - 1 = (l - 1).toNat := by lia
  apply Below_high T.levels (by lia) (by lia)
  rw [Int.toNat_of_nonneg (by lia), Int.toNat_of_nonneg (by lia), same]
  exact exceeds

theorem Progress.start (w C : List Int) (K : Int) (base : List (Int × Int)) {t s top : Int} (nonnegative : 0 ≤ top)
    (settled : t = 0 → s = 0) : Progress w C K base [] t s top t s top where
  desc := trivial
  bound_lo := nonnegative
  bound_hi := Int.le_refl _
  count := by simp [used]
  sum := by simp [usedSum]
  listed := by simp [Tail]
  settled := settled

theorem Progress.rebound {base extra : List (Int × Int)} {t s top t' s' bound bound' : Int}
    (p : Progress w C K base extra t s top t' s' bound) (nonnegative : 0 ≤ bound') (below : bound' ≤ bound)
    (same : Lst w C bound.toNat t' s' = Lst w C bound'.toNat t' s') :
    Progress w C K base extra t s top t' s' bound' where
  desc := p.desc
  bound_lo := nonnegative
  bound_hi := Int.le_trans below p.bound_hi
  count := p.count
  sum := p.sum
  listed := by rw [p.listed, same]
  settled := p.settled

theorem Progress.push {base extra : List (Int × Int)} {t s top t' s' bound l a : Int}
    (p : Progress w C K base extra t s top t' s' bound) (level : 1 ≤ l) (below : l ≤ bound) (count : 1 ≤ a)
    (bounded : a ≤ K) (settled : t' - a = 0 → s' - a * w⟦l⟧ = 0)
    (split : Lst w C bound.toNat t' s' =
      (Lst w C (l - 1).toNat (t' - a) (s' - a * w⟦l⟧)).map (List.replicate a.toNat w⟦l⟧ ++ ·) ++
        Below w C l.toNat a.toNat t' s') :
    Progress w C K base (extra ++ [(l, a)]) t s top (t' - a) (s' - a * w⟦l⟧) (l - 1) where
  desc := Desc_append p.desc (show Desc K bound [(l, a)] from ⟨level, below, count, bounded, trivial⟩) p.bound_hi
  bound_lo := by lia
  bound_hi := by
    rw [floor_append]
    exact Int.le_refl _
  count := by
    have previous := p.count
    rw [used_append]
    simp only [used]
    lia
  sum := by
    have previous := p.sum
    rw [usedSum_append]
    simp only [usedSum]
    lia
  listed := by
    have count : t - used extra = t' := by have := p.count; lia
    have sum : s - usedSum w extra = s' := by have := p.sum; lia
    rw [p.listed, split, Tail_append, count, sum]
    simp [Tail, parts, parts_append, List.append_assoc]
  settled := settled

variable {old_x x old_lev lev old_cnt cnt v : List Int} {depth t s top k depth' t' s' bound : Int}

theorem DescendCore.tables
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound) :
    Tables w C sums ms capped k := by
  have T := core.input.tables
  rw [core.k_eq, core.x_len]
  exact T

theorem DescendCore.limits
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound) :
    t' ≤ k ∧ bound ≤ (C.length : Int) - 1 := by
  have base := used_nonneg core.input.stack.desc
  have extra := used_nonneg core.progress.desc
  have total := core.input.stack.t_eq
  have count := core.progress.count
  have first := floor_le core.input.stack.desc
  have second := floor_le core.progress.desc
  have top_hi := core.input.top_hi
  have bound_hi := core.progress.bound_hi
  have k_eq := core.k_eq
  have x_len := core.x_len
  constructor <;> lia

theorem DescendCore.desc
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound) :
    Desc x.length ((C.length : Int) - 1) (frames lev cnt depth') := by
  have extra := core.progress.desc
  rw [core.extends_old, core.x_len] at *
  exact Desc_append core.input.stack.desc extra core.input.top_hi

theorem DescendCore.count
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound) :
    t' + used (frames lev cnt depth') = x.length := by
  have total := core.input.stack.t_eq
  have count := core.progress.count
  rw [core.extends_old, used_append, core.x_len]
  lia

theorem DescendCore.sum
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound) :
    s' + usedSum w (frames lev cnt depth') = s + usedSum w (frames old_lev old_cnt depth) := by
  have sum := core.progress.sum
  rw [core.extends_old, usedSum_append]
  lia

theorem DescendCore.stack
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound)
    (filled : x.take (x.length - t').toNat = parts w (frames lev cnt depth')) :
    Stack w C x lev cnt depth' t' s' where
  depth_lo := core.depth_lo
  depth_hi := core.depth_hi
  lev_len := by
    rw [core.lev_len, core.x_len]
    exact core.input.stack.lev_len
  cnt_len := by
    rw [core.cnt_len, core.lev_len]
    exact core.input.stack.cnt_len
  desc := core.desc
  t_lo := core.t_lo
  t_eq := core.count
  s_lo := core.s_lo
  s_fit := by
    have fit := core.input.stack.s_fit
    have sum := core.sum
    lia
  pre := filled

theorem DescendCore.room
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound)
    (parts : 1 ≤ t') (level : 1 ≤ bound) : depth' + 1 ≤ lev.length := by
  have same : cnt.length = lev.length := by
    rw [core.cnt_len, core.lev_len]
    exact core.input.stack.cnt_len
  have length := frames_length lev cnt depth' core.depth_lo core.depth_hi same
  have short := length_le_used core.desc
  have deep := length_add_floor core.desc
  have count := core.count
  have lower := floor_mono (added old_lev old_cnt lev cnt depth depth') core.input.top_hi
  have bound_hi := core.progress.bound_hi
  have split : floor ((C.length : Int) - 1) (frames lev cnt depth') =
      floor (floor ((C.length : Int) - 1) (frames old_lev old_cnt depth))
        (added old_lev old_cnt lev cnt depth depth') := by
    rw [core.extends_old, floor_append]
  have target : (lev.length : Int) = min (old_x.length : Int) ((C.length : Int) - 1) := by
    rw [core.lev_len]
    exact core.input.stack.lev_len
  have x_len := core.x_len
  rw [target]
  apply Int.le_min.mpr
  constructor <;> lia

theorem DescendCore.descended
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound)
    (filled : x.take (x.length - t').toNat = parts w (frames lev cnt depth')) (found : Bool)
    (result : Lst w C bound.toNat t' s' = if found = true then [[]] else []) (done : found = true → t' = 0) :
    Descended w C old_x x old_lev lev old_cnt cnt depth t s top found depth' t' s' where
  stack := core.stack filled
  x_len := core.x_len
  extends_old := core.extends_old
  desc := core.progress.desc
  sum := core.sum
  listed := by
    rw [core.progress.listed, result, ← core.extends_old]
    cases found with
    | false => simp
    | true =>
      have full := filled
      rw [done rfl] at full
      simp only [Int.sub_zero, Int.toNat_natCast, List.take_length] at full
      simp [← full]
  done := done

theorem DescendCore.rebound {bound' : Int}
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound)
    (nonnegative : 0 ≤ bound') (below : bound' ≤ bound)
    (same : Lst w C bound.toNat t' s' = Lst w C bound'.toNat t' s') :
    DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound' :=
  { core with progress := core.progress.rebound nonnegative below same }

theorem DescendCore.refill {x' : List Int}
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound)
    (same : x'.length = x.length) :
    DescendCore w C sums ms old_x x' old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound where
  input := core.input
  x_len := by rw [same, core.x_len]
  lev_len := core.lev_len
  cnt_len := core.cnt_len
  k_eq := by rw [same, core.k_eq]
  depth_lo := core.depth_lo
  depth_hi := core.depth_hi
  t_lo := core.t_lo
  s_lo := core.s_lo
  extends_old := core.extends_old
  progress := by
    rw [same]
    exact core.progress

theorem DescendCore.push {l a : Int}
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound)
    (level : 1 ≤ l) (below : l ≤ bound) (count : 1 ≤ a) (fits : a ≤ t') (rest : 0 ≤ s' - a * w⟦l⟧)
    (settled : t' - a = 0 → s' - a * w⟦l⟧ = 0)
    (split : Lst w C bound.toNat t' s' =
      (Lst w C (l - 1).toNat (t' - a) (s' - a * w⟦l⟧)).map (List.replicate a.toNat w⟦l⟧ ++ ·) ++
        Below w C l.toNat a.toNat t' s') :
    DescendCore w C sums ms old_x x old_lev (lev.set (depth' + 1 - 1).toNat l) old_cnt
      (cnt.set (depth' + 1 - 1).toNat a) v capped depth t s top k (depth' + 1) (t' - a) (s' - a * w⟦l⟧) (l - 1) := by
  have room := core.room (by lia) (by lia)
  have same : cnt.length = lev.length := by
    rw [core.cnt_len, core.lev_len]
    exact core.input.stack.cnt_len
  have limits := core.limits
  have k_eq := core.k_eq
  have grown : frames (lev.set (depth' + 1 - 1).toNat l) (cnt.set (depth' + 1 - 1).toNat a) (depth' + 1) =
      frames old_lev old_cnt depth ++ (added old_lev old_cnt lev cnt depth depth' ++ [(l, a)]) := by
    rw [frames_push lev cnt depth' l a core.depth_lo (by lia) same, core.extends_old, List.append_assoc]
  have extra := added_eq grown
  exact {
    input := core.input
    x_len := core.x_len
    lev_len := by rw [List.length_set, core.lev_len]
    cnt_len := by rw [List.length_set, core.cnt_len]
    k_eq := core.k_eq
    depth_lo := by have := core.depth_lo; lia
    depth_hi := by rw [List.length_set]; exact room
    t_lo := by lia
    s_lo := rest
    extends_old := by rw [extra]; exact grown
    progress := by
      rw [extra]
      exact core.progress.push level below count (by lia) settled split }

theorem descend_start (input : DescendInput w C sums ms x lev cnt v capped depth t s top) :
    DescendOuter w C sums ms x x lev lev cnt cnt v capped depth t s top true x.length depth t s top := by
  have extra : added lev cnt lev cnt depth depth = [] := added_eq (by simp)
  exact {
    core := {
      input := input
      x_len := rfl
      lev_len := rfl
      cnt_len := rfl
      k_eq := rfl
      depth_lo := input.stack.depth_lo
      depth_hi := input.stack.depth_hi
      t_lo := input.stack.t_lo
      s_lo := input.stack.s_lo
      extends_old := by simp [extra]
      progress := by
        rw [extra]
        exact Progress.start w C x.length _ input.top_lo input.settled }
    found_eq := rfl
    filled := input.stack.pre }

variable {found : Bool} {i_next i_iter : Int × Int × Unit} {a l : Int}

theorem descend_fill_range
    (fill : DescendFill w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k i_next a l depth'
      t' s' i_iter) :
    1 ≤ i_next.1 ∧ i_next.1 ≤ x.length ∧ 1 ≤ l ∧ l ≤ v.length ∧ 0 ≤ a * w⟦l⟧ ∧ a * w⟦l⟧ ≤ s' ∧ a ≤ t' ∧
      t' ≤ x.length ∧ i_next.2.1 = i_next.1 ∧ i_iter.2.1 = k - t' + a ∧ k = x.length ∧ 1 ≤ a ∧
      l ≤ w.length ∧ i_next.1 ≤ k - t' + a := by
  have same := fill.core.input.same
  subst same
  have product := Int.mul_nonneg (by have := fill.a_lo; lia : 0 ≤ a) (Int.le_of_lt fill.w_pos)
  have k_eq := fill.core.k_eq
  have t_lo := fill.core.t_lo
  have s_lo := fill.core.s_lo
  have bound_lo := fill.core.progress.bound_lo
  have t_hi := fill.t_hi
  have l_hi := fill.l_hi
  have cur_lo := fill.cur_lo
  have cur_hi := fill.cur_hi
  have a_lo := fill.a_lo
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, fill.state, fill.stop, k_eq, a_lo, l_hi, cur_hi⟩ <;> lia

theorem descend_fill_step
    (fill : DescendFill w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k i_next a l depth'
      t' s' i_iter) (more : ¬i_next.2.1 = i_iter.2.1) :
    DescendFill w C sums ms old_x (x.set (i_next.1 - 1).toNat v⟦l⟧) old_lev lev old_cnt cnt v capped depth t s top
      true k (i_next.2.1 + 1, i_next.2.1 + 1, ()) a l depth' t' s' i_iter := by
  have range := descend_fill_range fill
  have same := fill.core.input.same
  subst same
  have state := fill.state
  have stop := fill.stop
  have cur_lo := fill.cur_lo
  have cur_hi := fill.cur_hi
  exact {
    core := fill.core.refill (List.length_set ..)
    found_eq := rfl
    a_lo := fill.a_lo
    t_hi := fill.t_hi
    l_hi := fill.l_hi
    w_pos := fill.w_pos
    stop := stop
    cur_lo := by show k - t' + 1 ≤ i_next.2.1 + 1; lia
    cur_hi := by show i_next.2.1 + 1 ≤ k - t' + a; lia
    state := rfl
    filled := by
      show List.take (i_next.2.1 + 1 - 1).toNat (x.set (i_next.1 - 1).toNat w⟦l⟧) ++
        List.replicate (k - t' + a - (i_next.2.1 + 1 - 1)).toNat w⟦l⟧ = _
      have first : (i_next.2.1 + 1 - 1).toNat = i_next.1.toNat := by lia
      have second : (k - t' + a - (i_next.1 - 1)).toNat = (k - t' + a - (i_next.2.1 + 1 - 1)).toNat + 1 := by lia
      rw [← fill.filled, first, second]
      exact take_set_fill x i_next.1 w⟦l⟧ _ range.1 range.2.1 }

theorem descend_fill_done
    (fill : DescendFill w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k i_next a l depth'
      t' s' i_iter) (last : i_next.2.1 = i_iter.2.1) :
    DescendOuter w C sums ms old_x (x.set (i_next.1 - 1).toNat v⟦l⟧) old_lev lev old_cnt cnt v capped depth t s top
      true k depth' (t' - a) (s' - a * w⟦l⟧) (l - 1) := by
  have range := descend_fill_range fill
  have same := fill.core.input.same
  subst same
  have state := fill.state
  have stop := fill.stop
  have k_eq := fill.core.k_eq
  exact {
    core := fill.core.refill (List.length_set ..)
    found_eq := rfl
    filled := by
      have first : (((x.set (i_next.1 - 1).toNat w⟦l⟧).length : Int) - (t' - a)).toNat = i_next.1.toNat := by
        rw [List.length_set]
        lia
      have second : (k - t' + a - (i_next.1 - 1)).toNat = 0 + 1 := by lia
      have step := take_set_fill x i_next.1 w⟦l⟧ 0 range.1 range.2.1
      rw [← fill.filled, first, second, ← step]
      simp }

theorem descend_outer_range
    (outer : DescendOuter w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k depth' t' s'
      bound) (parts : 0 < t') :
    1 ≤ t' ∧ t' ≤ ms.length ∧ 0 ≤ ms⟦t'⟧ ∧ 0 ≤ s' ∧ 0 ≤ bound ∧ bound ≤ w.length ∧
      bound ≤ 1152921504606846975 ∧ found = true := by
  have T := outer.core.tables
  have limits := outer.core.limits
  have mins_len := T.mins_len
  have value := T.ms_lo (j := t') (by lia) (by lia)
  have s_lo := outer.core.s_lo
  have bound_lo := outer.core.progress.bound_lo
  have w_len := T.w_len
  have capped_eq := T.capped_eq
  have capped_small := T.capped_small
  refine ⟨?_, ?_, value, s_lo, bound_lo, ?_, ?_, outer.found_eq⟩ <;> lia

theorem DescendCore.choice_range
    (core : DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' bound)
    (parts : 0 < t') (level : 1 ≤ l) (below : l ≤ bound) :
    l + 1 ≤ C.length ∧ l ≤ w.length ∧ 0 ≤ C⟦l⟧ ∧ 0 ≤ C⟦l + 1⟧ ∧ 1 ≤ C⟦l + 1⟧ - C⟦l⟧ ∧ 0 < w⟦l⟧ ∧ t' ≤ k ∧
      (ms.length : Int) = k + 1 ∧ 0 ≤ s' ∧ k = x.length ∧
      (∀ c : Int, 0 ≤ c → c ≤ C⟦l + 1⟧ - C⟦l⟧ → 0 ≤ c * w⟦l⟧ ∧ c * w⟦l⟧ ≤ IntTy.i64.max) ∧
      (∀ j : Int, 1 ≤ j → j ≤ k + 1 → 0 ≤ ms⟦j⟧) := by
  have T := core.tables
  have limits := core.limits
  have w_len := T.w_len
  have inside : l ≤ (C.length : Int) - 1 := by lia
  have capacity := T.cap_lo level inside
  refine ⟨by lia, by lia, T.C_lo (by lia) (by lia), T.C_lo (by lia) (by lia), capacity.2 (by lia),
    T.w_pos level inside, limits.1, T.mins_len, core.s_lo, core.k_eq, ?_, ?_⟩
  · intro c nonnegative bounded
    exact T.product level inside nonnegative bounded
  · intro j positive bounded
    exact T.ms_lo positive bounded

theorem descend_choice_range
    (outer : DescendOuter w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k depth' t' s'
      bound) (parts : 0 < t') (level : 1 ≤ l) (below : l ≤ bound) :
    l + 1 ≤ C.length ∧ l ≤ w.length ∧ 0 ≤ C⟦l⟧ ∧ 0 ≤ C⟦l + 1⟧ ∧ 1 ≤ max 1 (t' - C⟦l⟧) ∧
      max 1 (t' - C⟦l⟧) ≤ t' ∧ t' - C⟦l⟧ ≤ max 1 (t' - C⟦l⟧) ∧ 1 ≤ min (C⟦l + 1⟧ - C⟦l⟧) t' ∧
      min (C⟦l + 1⟧ - C⟦l⟧) t' ≤ t' ∧ min (C⟦l + 1⟧ - C⟦l⟧) t' ≤ C⟦l + 1⟧ - C⟦l⟧ ∧
      (ms.length : Int) = k + 1 ∧ t' ≤ k ∧
      (max 1 (t' - C⟦l⟧) ≤ min (C⟦l + 1⟧ - C⟦l⟧) t' →
        0 ≤ max 1 (t' - C⟦l⟧) * w⟦l⟧ ∧ max 1 (t' - C⟦l⟧) * w⟦l⟧ ≤ IntTy.i64.max) ∧
      0 ≤ min (C⟦l + 1⟧ - C⟦l⟧) t' * w⟦l⟧ ∧ min (C⟦l + 1⟧ - C⟦l⟧) t' * w⟦l⟧ ≤ IntTy.i64.max ∧
      0 ≤ ms⟦t' - max 1 (t' - C⟦l⟧) + 1⟧ ∧ 0 ≤ ms⟦t' - min (C⟦l + 1⟧ - C⟦l⟧) t' + 1⟧ := by
  obtain ⟨C_len, w_len, C_lo, C_hi, capacity, value, t_hi, mins_len, s_lo, k_eq, product, mins⟩ :=
    outer.core.choice_range parts level below
  have hi_cap := Int.min_le_left (C⟦l + 1⟧ - C⟦l⟧) t'
  have hi_t := Int.min_le_right (C⟦l + 1⟧ - C⟦l⟧) t'
  have hi_lo : 1 ≤ min (C⟦l + 1⟧ - C⟦l⟧) t' := Int.le_min.mpr ⟨capacity, parts⟩
  have lo_lo := Int.le_max_left 1 (t' - C⟦l⟧)
  have lo_cap := Int.le_max_right 1 (t' - C⟦l⟧)
  have lo_t : max 1 (t' - C⟦l⟧) ≤ t' := Int.max_le.mpr ⟨parts, by lia⟩
  have high := product _ (by lia) hi_cap
  exact ⟨C_len, w_len, C_lo, C_hi, lo_lo, lo_t, lo_cap, hi_lo, hi_t, hi_cap, mins_len, t_hi,
    fun order => product _ (by lia) (by lia), high.1, high.2, mins _ (by lia) (by lia), mins _ (by lia) (by lia)⟩

theorem descend_outer_done
    (outer : DescendOuter w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k depth' t' s'
      bound) (stop : ¬0 < t') :
    Descended w C old_x x old_lev lev old_cnt cnt depth t s top true depth' t' s' := by
  have none : t' = 0 := by have := outer.core.t_lo; lia
  have settled := outer.core.progress.settled none
  apply outer.core.descended outer.filled true _ (fun _ => none)
  rw [none, settled, Lst_zero]
  simp

theorem descend_level
    (outer : DescendOuter w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k depth' t' s'
      bound) (parts : 0 < t') (nonnegative : 0 ≤ l) (below : l ≤ bound)
    (stop : l = bound ∨ s' - ms⟦t'⟧ < w⟦l + 1⟧) :
    DescendCore w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top k depth' t' s' l :=
  outer.core.rebound nonnegative below
    (outer.core.tables.skip nonnegative below outer.core.limits.2 parts outer.core.limits.1 stop)

theorem descend_outer_stuck
    (outer : DescendOuter w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k depth' t' s'
      bound) (parts : 0 < t') (nonnegative : 0 ≤ l) (below : l ≤ bound)
    (stop : l = bound ∨ s' - ms⟦t'⟧ < w⟦l + 1⟧) (zero : l = 0) :
    Descended w C old_x x old_lev lev old_cnt cnt depth t s top false depth' t' s' := by
  apply (descend_level outer parts nonnegative below stop).descended outer.filled false _ (fun h => by simp at h)
  rw [zero]
  exact Lst_level_zero w C s' parts

theorem descend_outer_infeasible
    (outer : DescendOuter w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k depth' t' s'
      bound) (parts : 0 < t') (nonnegative : 0 ≤ l) (below : l ≤ bound)
    (fits : l = 0 ∨ w⟦l⟧ ≤ s' - ms⟦t'⟧) (stop : l = bound ∨ s' - ms⟦t'⟧ < w⟦l + 1⟧) (positive : ¬l = 0)
    (fails : min (C⟦l + 1⟧ - C⟦l⟧) t' < max 1 (t' - C⟦l⟧) ∨
      s' - max 1 (t' - C⟦l⟧) * w⟦l⟧ < ms⟦t' - max 1 (t' - C⟦l⟧) + 1⟧) :
    Descended w C old_x x old_lev lev old_cnt cnt depth t s top false depth' t' s' := by
  have level : 1 ≤ l := by lia
  have core := descend_level outer parts nonnegative below stop
  have T := core.tables
  have limits := outer.core.limits
  obtain ⟨C_len, w_len, C_lo, C_hi, lo_lo, lo_t, lo_cap, hi_lo, hi_t, hi_cap, -⟩ :=
    descend_choice_range outer parts level below
  have inside : l ≤ (C.length : Int) - 1 := by lia
  have value : w⟦l⟧ ≤ s' - ms⟦t'⟧ := by lia
  have shape : max 1 (t' - C⟦l⟧) = 1 ∨ (max 1 (t' - C⟦l⟧) = t' - C⟦l⟧ ∧ 1 < max 1 (t' - C⟦l⟧)) := by
    rcases Int.le_total (t' - C⟦l⟧) 1 with small | large
    · exact Or.inl (Int.max_eq_left small)
    · rw [Int.max_eq_right large]
      lia
  apply core.descended outer.filled false _ (fun h => by simp at h)
  rw [Lst_choices w C t' s' level]
  simp only [Bool.false_eq_true, ite_false]
  generalize max 1 (t' - C⟦l⟧) = lo at *
  generalize min (C⟦l + 1⟧ - C⟦l⟧) t' = hi at *
  by_cases order : hi < lo
  · exact T.high level inside (by lia) (Or.inl (by lia))
  · have low : s' - lo * w⟦l⟧ < ms⟦t' - lo + 1⟧ := by
      rcases fails with first | second
      · lia
      · exact second
    rcases shape with one | ⟨deep, more⟩
    · subst one
      rw [Int.one_mul, Int.sub_add_cancel] at low
      lia
    · rw [T.low level inside limits.1 lo_lo (by lia) (by lia) low]
      exact T.high level inside (by lia) (Or.inl (by lia))

theorem descend_bisect_enter {lo : Int}
    (outer : DescendOuter w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k depth' t' s'
      bound) (parts : 0 < t') (nonnegative : 0 ≤ l) (below : l ≤ bound)
    (stop : l = bound ∨ s' - ms⟦t'⟧ < w⟦l + 1⟧) (positive : ¬l = 0) (lo_lo : 1 ≤ lo) (lo_cap : t' - C⟦l⟧ ≤ lo)
    (order : lo ≤ min (C⟦l + 1⟧ - C⟦l⟧) t') (feasible : ms⟦t' - lo + 1⟧ ≤ s' - lo * w⟦l⟧) :
    DescendBisect w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top true k
      (min (C⟦l + 1⟧ - C⟦l⟧) t') lo l depth' t' s' where
  core := descend_level outer parts nonnegative below stop
  found_eq := rfl
  filled := outer.filled
  l_lo := by lia
  t_pos := parts
  lo_lo := lo_lo
  lo_cap := lo_cap
  order := order
  hi_cap := Int.min_le_left _ _
  hi_t := Int.min_le_right _ _
  feasible := feasible
  maximal := Lst_choices w C t' s' (by lia)

variable {hi lo : Int}

theorem Tables.w_two (T : Tables w C sums ms capped K) {l : Int} (second : 2 ≤ l)
    (level : l ≤ (C.length : Int) - 1) : 2 ≤ w⟦l⟧ := by
  have first := T.levels.w_pos 1 (by lia) (by lia)
  have step := T.levels.w_inc 1 (by lia) (by lia)
  have order := w_mono T.levels (l' := 2) (l := l.toNat) (by lia) (by lia) (by lia)
  rw [Int.toNat_of_nonneg (by lia)] at order
  push_cast at first step order
  lia

theorem descend_bisect_range
    (bisect : DescendBisect w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k hi lo l depth'
      t' s') :
    found = true ∧ 1 ≤ lo ∧ lo ≤ hi ∧ hi ≤ t' ∧ 1 ≤ l ∧ l + 1 ≤ C.length ∧ l ≤ w.length ∧ (ms.length : Int) = k + 1 ∧
      t' ≤ k ∧ 0 ≤ s' ∧ k = x.length ∧ 0 ≤ depth' ∧ depth' + 1 ≤ lev.length ∧ cnt.length = lev.length ∧
      (lo < hi → 2 * hi ≤ IntTy.i64.max) ∧
      ∀ c : Int, lo ≤ c → c ≤ hi → 0 ≤ c * w⟦l⟧ ∧ c * w⟦l⟧ ≤ IntTy.i64.max ∧ 0 ≤ ms⟦t' - c + 1⟧ := by
  obtain ⟨C_len, w_len, C_lo, C_hi, capacity, value, t_hi, mins_len, s_lo, k_eq, product, mins⟩ :=
    bisect.core.choice_range bisect.t_pos bisect.l_lo (Int.le_refl l)
  have lo_lo := bisect.lo_lo
  have order := bisect.order
  have hi_t := bisect.hi_t
  have hi_cap := bisect.hi_cap
  have room := bisect.core.room (by have := bisect.t_pos; lia) bisect.l_lo
  have same : cnt.length = lev.length := by
    rw [bisect.core.cnt_len, bisect.core.lev_len]
    exact bisect.core.input.stack.cnt_len
  refine ⟨bisect.found_eq, lo_lo, order, hi_t, bisect.l_lo, C_len, w_len, mins_len, t_hi, s_lo, k_eq,
    bisect.core.depth_lo, room, same, ?_, ?_⟩
  · intro step
    have T := bisect.core.tables
    have lo_cap := bisect.lo_cap
    have l_lo := bisect.l_lo
    have second : 2 ≤ l := by
      apply Classical.byContradiction
      intro first
      have one : l = 1 := by lia
      have zero := T.levels.C_zero
      rw [one, zero] at lo_cap
      lia
    have double := T.w_two second (by lia)
    have bounds := product hi (by lia) (by lia)
    have scaled := Int.mul_le_mul_of_nonneg_left double (by lia : 0 ≤ hi)
    lia
  intro c above inside
  have bounds := product c (by lia) (by lia)
  exact ⟨bounds.1, bounds.2, mins _ (by lia) (by lia)⟩

theorem descend_bisect_up {c : Int}
    (bisect : DescendBisect w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k hi lo l depth'
      t' s') (above : lo < c) (inside : c ≤ hi) (feasible : ms⟦t' - c + 1⟧ ≤ s' - c * w⟦l⟧) :
    DescendBisect w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top true k hi c l depth' t' s' where
  core := bisect.core
  found_eq := rfl
  filled := bisect.filled
  l_lo := bisect.l_lo
  t_pos := bisect.t_pos
  lo_lo := by have := bisect.lo_lo; lia
  lo_cap := by have := bisect.lo_cap; lia
  order := inside
  hi_cap := bisect.hi_cap
  hi_t := bisect.hi_t
  feasible := feasible
  maximal := bisect.maximal

theorem descend_bisect_down {c : Int}
    (bisect : DescendBisect w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k hi lo l depth'
      t' s') (above : lo < c) (inside : c ≤ hi) (infeasible : ¬ms⟦t' - c + 1⟧ ≤ s' - c * w⟦l⟧) :
    DescendBisect w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top true k (c - 1) lo l depth' t'
      s' where
  core := bisect.core
  found_eq := rfl
  filled := bisect.filled
  l_lo := bisect.l_lo
  t_pos := bisect.t_pos
  lo_lo := bisect.lo_lo
  lo_cap := bisect.lo_cap
  order := by lia
  hi_cap := by have := bisect.hi_cap; lia
  hi_t := by have := bisect.hi_t; lia
  feasible := bisect.feasible
  maximal := by
    have range := descend_bisect_range bisect
    have lo_lo := bisect.lo_lo
    have lo_cap := bisect.lo_cap
    rw [bisect.maximal]
    exact bisect.core.tables.low bisect.l_lo (by lia) (by lia) (by lia) (by lia) (by lia) (by lia)

theorem descend_bisect_sum_input
    (bisect : DescendBisect w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k hi lo l depth'
      t' s') : SumInput C w sums capped (l - 1) (t' - lo) := by
  have T := bisect.core.tables
  have range := descend_bisect_range bisect
  have lo_cap := bisect.lo_cap
  have same : l - 1 + 1 = l := by lia
  exact {
    capped_eq := T.capped_eq
    capped_small := T.capped_small
    C_len := T.C_len
    w_len := T.w_len
    sums_len := T.sums_len
    levels := T.levels
    table := T.sumT
    fits := T.fits
    l_lo := by lia
    l_hi := by lia
    t_lo := by lia
    t_hi := by rw [same]; lia }

theorem descend_bisect_exceeds {limit : Int}
    (bisect : DescendBisect w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k hi lo l depth'
      t' s') (stop : ¬lo < hi) (value : limit = MaxS w C (l - 1).toNat (t' - lo))
    (exceeds : limit < s' - lo * w⟦l⟧) :
    Descended w C old_x x old_lev lev old_cnt cnt depth t s top false depth' t' s' := by
  have range := descend_bisect_range bisect
  have same : hi = lo := by lia
  subst same
  apply bisect.core.descended bisect.filled false _ (fun h => by simp at h)
  rw [bisect.maximal]
  exact bisect.core.tables.high bisect.l_lo (by lia) (by lia) (Or.inr (by lia))

theorem descend_fill_start {limit : Int}
    (bisect : DescendBisect w C sums ms old_x x old_lev lev old_cnt cnt v capped depth t s top found k hi lo l depth'
      t' s') (stop : ¬lo < hi) (value : limit = MaxS w C (l - 1).toNat (t' - lo))
    (fits : ¬limit < s' - lo * w⟦l⟧) :
    DescendFill w C sums ms old_x x old_lev (lev.set (depth' + 1 - 1).toNat l) old_cnt
      (cnt.set (depth' + 1 - 1).toNat lo) v capped depth t s top true k (k - t' + 1, k - t' + 1, ()) lo l
      (depth' + 1) t' s' (k - t' + 1, max (k - t' + lo) (k - t' + 1 - 1), ()) := by
  obtain ⟨-, lo_lo, order, hi_t, l_lo, C_len, w_len, mins_len, t_hi, s_lo, k_eq, depth_lo, room, lengths, -,
    product⟩ :=
    descend_bisect_range bisect
  have same : hi = lo := by lia
  subst same
  have T := bisect.core.tables
  have feasible := bisect.feasible
  have bounds := product hi (by lia) (by lia)
  have settled : t' - hi = 0 → s' - hi * w⟦l⟧ = 0 := by
    intro none
    rw [none] at feasible value
    rw [MaxS_nonpos w C _ (Int.le_refl 0)] at value
    have zero := T.minT.zero
    simp only [Int.zero_add] at feasible
    lia
  have split := bisect.maximal
  rw [Below_peel w C t' s' (by lia) (by lia)] at split
  have grown := frames_push lev cnt depth' l hi depth_lo (by lia) lengths
  exact {
    core := bisect.core.push l_lo (Int.le_refl l) lo_lo hi_t (by lia) settled split
    found_eq := rfl
    a_lo := lo_lo
    t_hi := t_hi
    l_hi := w_len
    w_pos := T.w_pos l_lo (by lia)
    stop := Int.max_eq_left (by lia)
    cur_lo := Int.le_refl _
    cur_hi := by show k - t' + 1 ≤ k - t' + hi; lia
    state := rfl
    filled := by
      show List.take (k - t' + 1 - 1).toNat x ++ List.replicate (k - t' + hi - (k - t' + 1 - 1)).toNat w⟦l⟧ = _
      have first : (k - t' + 1 - 1).toNat = ((x.length : Int) - t').toNat := by lia
      have second : (k - t' + hi - (k - t' + 1 - 1)).toNat = hi.toNat := by lia
      rw [grown, parts_append, first, second, bisect.filled]
      simp [parts] }

end Partitions
