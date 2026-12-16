/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Partitions.NextLoops

open Vjl

namespace Partitions.NextFacts

open Partitions

variable {w C : List Int} {K top : Int} {f g : List (Int × Int)}

theorem frames_succ (lev cnt : List Int) {d : Int} (positive : 1 ≤ d) (lev_hi : d ≤ lev.length)
    (cnt_hi : d ≤ cnt.length) : frames lev cnt d = frames lev cnt (d - 1) ++ [(lev⟦d⟧, cnt⟦d⟧)] := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, d = (n : Int) + 1 := ⟨(d - 1).toNat, by lia⟩
  have next : ((n : Int) + 1).toNat = n + 1 := by lia
  have previous : ((n : Int) + 1 - 1).toNat = n := by lia
  have lev_lt : n < lev.length := by lia
  have cnt_lt : n < cnt.length := by lia
  unfold frames idx
  rw [next, previous, List.take_add_one]
  have entry : (lev.zip cnt)[n]? = some (lev[n], cnt[n]) := by grind
  simp [List.getD_eq_getElem?_getD, lev_lt, cnt_lt, entry]

theorem frames_set (lev cnt : List Int) {d : Int} (c : Int) (positive : 1 ≤ d) (lev_hi : d ≤ lev.length)
    (cnt_hi : d ≤ cnt.length) :
    frames lev (cnt.set (d - 1).toNat c) d = frames lev cnt (d - 1) ++ [(lev⟦d⟧, c)] := by
  rw [frames_succ lev _ positive lev_hi (by simpa using cnt_hi), idx_set, ite_eq_left rfl, ite_eq_left (by lia)]
  congr 1
  unfold frames
  generalize (d - 1).toNat = n
  apply List.ext_getElem?
  intro i
  by_cases small : i < n
  · have other : n ≠ i := by lia
    simp [small, List.zip_eq_zipWith, List.getElem?_zipWith, other]
  · simp [List.getElem?_take, small]

theorem frames_zero (lev cnt : List Int) : frames lev cnt 0 = [] := by
  simp [frames]

theorem usedSum_nonneg {r : Nat} (D : Levels w C r) (descending : Desc K top f) (level : top ≤ r) :
    0 ≤ usedSum w f := by
  induction f generalizing top with
  | nil => simp [usedSum]
  | cons frame f ih =>
    obtain ⟨l, a⟩ := frame
    obtain ⟨low, below, positive, -, rest⟩ := descending
    have tail := ih rest (by lia)
    obtain ⟨n, rfl⟩ : ∃ n : Nat, l = (n : Int) := ⟨l.toNat, by lia⟩
    have value := D.w_pos n (by lia) (by lia)
    have term : 0 ≤ a * w⟦(n : Int)⟧ := Int.mul_nonneg (by lia) (by lia)
    simp only [usedSum]
    lia

theorem take_prefix {x A B : List Int} {n m : Nat} (full : x.take n = A ++ B) (len : A.length = m) :
    x.take m = A := by
  have order : m ≤ n := by
    have lengths := congrArg List.length full
    simp only [List.length_take, List.length_append] at lengths
    have bound := Nat.min_le_left n x.length
    lia
  have nested : x.take m = (x.take n).take m := by rw [List.take_take, Nat.min_eq_left order]
  rw [nested, full, List.take_left' len]

theorem Tail_top (w C : List Int) (P : List (Int × Int)) (l a t s : Int) :
    Tail w C (P ++ [(l, a)]) t s [] =
      (Below w C l.toNat a.toNat (t - used P) (s - usedSum w P)).map (parts w P ++ ·) ++ Tail w C P t s [] := by
  rw [Tail_append]
  simp [Tail]

theorem Tail_pop {r : Nat} (D : Levels w C r) (P : List (Int × Int)) {l a t s : Int} (low : 1 ≤ l) (level : l ≤ r)
    (positive : 1 ≤ a)
    (exceeds : C⟦l⟧ < t - used P - (a - 1) ∨
      MaxS w C (l - 1).toNat (t - used P - (a - 1)) < s - usedSum w P - (a - 1) * w⟦l⟧) :
    Tail w C (P ++ [(l, a)]) t s [] = Tail w C P t s [] := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, l = (n : Int) := ⟨l.toNat, by lia⟩
  obtain ⟨b, rfl⟩ : ∃ b : Nat, a = (b : Int) + 1 := ⟨(a - 1).toNat, by lia⟩
  have previous : ((n : Int) - 1).toNat = n - 1 := by lia
  have count : ((b : Int) + 1).toNat = b + 1 := by lia
  have same : (b : Int) + 1 - 1 = b := by lia
  rw [previous, same] at exceeds
  rw [Tail_top, Int.toNat_natCast, count, Below_high D (by lia) (by lia) b exceeds]
  simp

theorem Tail_lower (w C : List Int) (P : List (Int × Int)) {l a : Int} (t s : Int) (low : 1 ≤ l)
    (positive : 1 ≤ a) :
    Tail w C (P ++ [(l, a)]) t s [] =
      (Lst w C (l - 1).toNat (t - used P - (a - 1)) (s - usedSum w P - (a - 1) * w⟦l⟧)).map
        (parts w (P ++ [(l, a - 1)]) ++ ·) ++ Tail w C (P ++ [(l, a - 1)]) t s [] := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, l = (n : Int) := ⟨l.toNat, by lia⟩
  obtain ⟨b, rfl⟩ : ∃ b : Nat, a = (b : Int) + 1 := ⟨(a - 1).toNat, by lia⟩
  have previous : ((n : Int) - 1).toNat = n - 1 := by lia
  have count : ((b : Int) + 1).toNat = b + 1 := by lia
  have same : (b : Int) + 1 - 1 = b := by lia
  rw [Tail_top, Tail_top, Int.toNat_natCast, count, Below_succ, parts_append, previous, same, Int.toNat_natCast]
  simp [parts, List.append_assoc]

def Lowered (P : List (Int × Int)) (l a : Int) (F : List (Int × Int)) : Prop :=
  (a - 1 ≠ 0 ∧ F = P ++ [(l, a - 1)]) ∨ (a - 1 = 0 ∧ F = P)

variable {P F G : List (Int × Int)} {l a : Int}

theorem Lowered.used (lowered : Lowered P l a F) : used F = used P + (a - 1) := by
  rcases lowered with ⟨-, rfl⟩ | ⟨zero, rfl⟩
  · simp [used_append, Partitions.used]
  · lia

theorem Lowered.usedSum (w : List Int) (lowered : Lowered P l a F) :
    usedSum w F = usedSum w P + (a - 1) * w⟦l⟧ := by
  rcases lowered with ⟨-, rfl⟩ | ⟨zero, rfl⟩
  · simp [usedSum_append, Partitions.usedSum]
  · simp [zero]

theorem Lowered.parts (w : List Int) (lowered : Lowered P l a F) : parts w F = parts w (P ++ [(l, a - 1)]) := by
  rcases lowered with ⟨-, rfl⟩ | ⟨zero, rfl⟩
  · rfl
  · simp [zero, parts_append, Partitions.parts]

theorem Lowered.Tail (w C : List Int) (t s : Int) (lowered : Lowered P l a F) :
    Tail w C F t s [] = Tail w C (P ++ [(l, a - 1)]) t s [] := by
  rcases lowered with ⟨-, rfl⟩ | ⟨zero, rfl⟩
  · rfl
  · rw [Tail_top, zero]
    simp [Below_zero]

theorem Lowered.weight (base : Nat) (lowered : Lowered P l a F) :
    weight base F = weight base P + (a - 1).toNat * base ^ l.toNat := by
  rcases lowered with ⟨-, rfl⟩ | ⟨zero, rfl⟩
  · simp [weight_append, Partitions.weight]
  · simp [zero]

theorem Lowered.Desc (lowered : Lowered P l a F) (below : Desc K top P) (low : 1 ≤ l) (high : l ≤ floor top P)
    (positive : 1 ≤ a) (bounded : a ≤ K) : Desc K top F := by
  rcases lowered with ⟨nonzero, rfl⟩ | ⟨zero, rfl⟩
  · rw [Desc_append_iff]
    exact ⟨below, low, high, by lia, by lia, trivial⟩
  · exact below

theorem Lowered.floor (lowered : Lowered P l a F) (high : l ≤ floor top P) : l - 1 ≤ floor top F := by
  rcases lowered with ⟨-, rfl⟩ | ⟨zero, rfl⟩
  · rw [floor_append]
    simp [Partitions.floor]
  · lia

theorem step_listed {t s N : Int} (found : Bool) (x : List Int) (low : 1 ≤ l) (positive : 1 ≤ a)
    (lowered : Lowered P l a F) (count : t + used P + a = K) (sum : s + usedSum w P + a * w⟦l⟧ = N)
    (listed : (Lst w C (l - 1).toNat (t + 1) (s + w⟦l⟧)).map (parts w F ++ ·) =
      (if found then [x] else []) ++ Tail w C G (t + 1) (s + w⟦l⟧) (parts w F)) :
    Tail w C (P ++ [(l, a)]) K N [] = (if found then [x] else []) ++ Tail w C (F ++ G) K N [] := by
  have parts_left : K - used P - (a - 1) = t + 1 := by lia
  have sum_left : N - usedSum w P - (a - 1) * w⟦l⟧ = s + w⟦l⟧ := by lia
  have parts_new : K - used F = t + 1 := by
    rw [lowered.used]
    lia
  have sum_new : N - usedSum w F = s + w⟦l⟧ := by
    rw [lowered.usedSum]
    lia
  rw [Tail_lower w C P K N low positive, parts_left, sum_left, ← lowered.parts, ← lowered.Tail, listed,
    Tail_append, parts_new, sum_new, List.nil_append, List.append_assoc]

theorem step_weight {base : Nat} (lowered : Lowered P l a F) (positive : 1 ≤ a)
    (small : weight base G < base ^ l.toNat) : weight base (F ++ G) < weight base (P ++ [(l, a)]) := by
  have count : a.toNat = (a - 1).toNat + 1 := by lia
  rw [weight_append, weight_append, lowered.weight]
  simp only [weight, count, Nat.succ_mul]
  lia

theorem pop_weight {base : Nat} (P : List (Int × Int)) (l : Int) (positive : 1 ≤ a) (base_pos : 0 < base) :
    weight base P < weight base (P ++ [(l, a)]) := by
  have count : a.toNat = (a - 1).toNat + 1 := by lia
  have power : 0 < base ^ l.toNat := Nat.pow_pos base_pos
  rw [weight_append]
  simp only [weight, count, Nat.succ_mul]
  lia

structure Top (w C x lev cnt : List Int) (d t s : Int) : Prop where
  d_lo : 1 ≤ d
  lev_hi : d ≤ lev.length
  cnt_hi : d ≤ cnt.length
  split : frames lev cnt d = frames lev cnt (d - 1) ++ [(lev⟦d⟧, cnt⟦d⟧)]
  below : Desc x.length ((C.length : Int) - 1) (frames lev cnt (d - 1))
  l_lo : 1 ≤ lev⟦d⟧
  l_floor : lev⟦d⟧ ≤ floor ((C.length : Int) - 1) (frames lev cnt (d - 1))
  l_hi : lev⟦d⟧ ≤ (C.length : Int) - 1
  l_w : lev⟦d⟧ ≤ w.length
  a_lo : 1 ≤ cnt⟦d⟧
  a_hi : cnt⟦d⟧ ≤ x.length
  value : 0 < w⟦lev⟦d⟧⟧
  t_lo : 0 ≤ t
  s_lo : 0 ≤ s
  count : t + used (frames lev cnt (d - 1)) + cnt⟦d⟧ = x.length
  used_lo : 0 ≤ used (frames lev cnt (d - 1))
  rest : 0 ≤ usedSum w (frames lev cnt (d - 1))
  sum_eq : usedSum w (frames lev cnt d) = usedSum w (frames lev cnt (d - 1)) + cnt⟦d⟧ * w⟦lev⟦d⟧⟧
  total : s + usedSum w (frames lev cnt (d - 1)) + cnt⟦d⟧ * w⟦lev⟦d⟧⟧ ≤ IntTy.i64.max
  slack : 0 ≤ (cnt⟦d⟧ - 1) * w⟦lev⟦d⟧⟧
  pre : x.take (x.length - t).toNat =
    parts w (frames lev cnt (d - 1)) ++ List.replicate cnt⟦d⟧.toNat w⟦lev⟦d⟧⟧

theorem Top.of {x lev cnt : List Int} {d t s : Int} (D : Levels w C (C.length - 1)) (C_len : 1 ≤ C.length)
    (w_len : (C.length : Int) - 1 ≤ w.length) (S : Stack w C x lev cnt d t s) (positive : 0 < d) :
    Top w C x lev cnt d t s := by
  have depth_hi := S.depth_hi
  have split := frames_succ lev cnt (by lia : 1 ≤ d) depth_hi (by rw [S.cnt_len]; exact depth_hi)
  have desc := S.desc
  rw [split, Desc_append_iff] at desc
  obtain ⟨below, l_lo, l_floor, a_lo, a_hi, -⟩ := desc
  have l_hi := floor_le below
  have value : 0 < w⟦lev⟦d⟧⟧ := by
    have known := D.w_pos lev⟦d⟧.toNat (by lia) (by lia)
    rwa [Int.toNat_of_nonneg (by lia)] at known
  have count := S.t_eq
  have total := S.s_fit
  have pre := S.pre
  have sum_eq : usedSum w (frames lev cnt d) =
      usedSum w (frames lev cnt (d - 1)) + cnt⟦d⟧ * w⟦lev⟦d⟧⟧ := by
    rw [split]
    simp [usedSum_append, usedSum]
  rw [sum_eq] at total
  rw [split] at count pre
  simp only [used_append, used, parts_append, parts, List.append_nil] at count pre
  exact {
    d_lo := by lia
    lev_hi := depth_hi
    cnt_hi := by rw [S.cnt_len]; exact depth_hi
    split := split
    below := below
    l_lo := l_lo
    l_floor := l_floor
    l_hi := by lia
    l_w := by lia
    a_lo := a_lo
    a_hi := a_hi
    value := value
    t_lo := S.t_lo
    s_lo := S.s_lo
    count := by lia
    used_lo := used_nonneg below
    rest := usedSum_nonneg D below (by lia)
    sum_eq := sum_eq
    total := by lia
    slack := Int.mul_nonneg (by lia) (by lia)
    pre := pre }

variable {sums minsums old_x x old_lev lev old_cnt cnt v : List Int} {capped depth t s d t_2 s_2 : Int}

theorem frame (I : NextLoop w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s d t_2 s_2)
    (positive : 0 < d) : Top w C x lev cnt d t_2 s_2 :=
  Top.of I.input.tables.levels I.input.tables.C_len I.input.tables.w_len I.stack positive

theorem start (I : NextInput w C sums minsums x lev cnt v capped depth t s) :
    NextLoop w C sums minsums x x lev lev cnt cnt v capped depth t s depth t s :=
  ⟨I, I.stack, rfl, rfl, rfl, Nat.le_refl _⟩

theorem finish (I : NextLoop w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s d t_2 s_2)
    (stop : ¬0 < d) : Advanced w C old_x x old_lev lev old_cnt cnt depth t s false d t_2 s_2 := by
  have zero : d = 0 := by
    have := I.stack.depth_lo
    lia
  subst zero
  exact {
    stack := I.stack
    x_len := I.x_len
    sum := I.sum
    listed := by simpa [frames_zero, Tail] using I.listed
    done := fun impossible => by contradiction
    exhausted := fun _ => rfl }

theorem pop (I : NextLoop w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s d t_2 s_2)
    (positive : 0 < d)
    (exceeds : C⟦lev⟦d⟧⟧ < t_2 + 1 ∨ MaxS w C (lev⟦d⟧ - 1).toNat (t_2 + 1) < s_2 + w⟦lev⟦d⟧⟧) :
    NextLoop w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s (d - 1)
        (t_2 + 1 + (cnt⟦d⟧ - 1)) (s_2 + w⟦lev⟦d⟧⟧ + (cnt⟦d⟧ - 1) * w⟦lev⟦d⟧⟧) ∧
      weight (x.length + 1) (frames lev cnt (d - 1)) < weight (x.length + 1) (frames lev cnt d) := by
  have T := frame I positive
  have S := I.stack
  have C_len := I.input.tables.C_len
  have lighter : weight (x.length + 1) (frames lev cnt (d - 1)) < weight (x.length + 1) (frames lev cnt d) := by
    rw [T.split]
    exact pop_weight _ _ T.a_lo (by lia)
  have count := T.count
  have total := T.total
  have slack := T.slack
  have value := T.value
  have s_lo := T.s_lo
  have t_lo := T.t_lo
  have a_lo := T.a_lo
  have sum := I.sum
  rw [T.sum_eq] at sum
  have length := parts_length (w := w) T.below
  have parts_left : (x.length : Int) - used (frames lev cnt (d - 1)) - (cnt⟦d⟧ - 1) = t_2 + 1 := by lia
  have sum_left : s + usedSum w (frames old_lev old_cnt depth) - usedSum w (frames lev cnt (d - 1)) -
      (cnt⟦d⟧ - 1) * w⟦lev⟦d⟧⟧ = s_2 + w⟦lev⟦d⟧⟧ := by lia
  refine ⟨?_, lighter⟩
  exact {
    input := I.input
    stack := {
      depth_lo := by lia
      depth_hi := by have := S.depth_hi; lia
      lev_len := S.lev_len
      cnt_len := S.cnt_len
      desc := T.below
      t_lo := by lia
      t_eq := by lia
      s_lo := by lia
      s_fit := by lia
      pre := take_prefix T.pre (by lia) }
    x_len := I.x_len
    sum := by lia
    listed := by
      rw [I.listed, T.split]
      apply Tail_pop I.input.tables.levels _ T.l_lo (by have := T.l_hi; lia) T.a_lo
      rw [parts_left, sum_left]
      exact exceeds
    lighter := Nat.le_trans (Nat.le_of_lt lighter) I.lighter }

theorem lowered_pop (lev cnt : List Int) {d : Int} (zero : cnt⟦d⟧ - 1 = 0) :
    Lowered (frames lev cnt (d - 1)) lev⟦d⟧ cnt⟦d⟧ (frames lev cnt (d - 1)) :=
  Or.inr ⟨zero, rfl⟩

theorem lowered_set (T : Top w C x lev cnt d t_2 s_2) (nonzero : ¬cnt⟦d⟧ - 1 = 0) :
    Lowered (frames lev cnt (d - 1)) lev⟦d⟧ cnt⟦d⟧ (frames lev (cnt.set (d - 1).toNat (cnt⟦d⟧ - 1)) d) :=
  Or.inl ⟨nonzero, frames_set lev cnt _ T.d_lo T.lev_hi T.cnt_hi⟩

theorem ready (I : NextLoop w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s d t_2 s_2)
    (positive : 0 < d) {cnt1 : List Int} {d1 : Int} (cnt_len : cnt1.length = cnt.length) (d1_lo : 0 ≤ d1)
    (d1_hi : d1 ≤ d) (lowered : Lowered (frames lev cnt (d - 1)) lev⟦d⟧ cnt⟦d⟧ (frames lev cnt1 d1)) :
    DescendInput w C sums minsums x lev cnt1 v capped d1 (t_2 + 1) (s_2 + w⟦lev⟦d⟧⟧) (lev⟦d⟧ - 1) := by
  have T := frame I positive
  have S := I.stack
  have count := T.count
  have total := T.total
  have value := T.value
  have s_lo := T.s_lo
  have t_lo := T.t_lo
  have a_lo := T.a_lo
  have length := parts_length (w := w) T.below
  have successor : cnt⟦d⟧.toNat = (cnt⟦d⟧ - 1).toNat + 1 := by lia
  have full : x.take (x.length - t_2).toNat =
      parts w (frames lev cnt (d - 1) ++ [(lev⟦d⟧, cnt⟦d⟧ - 1)]) ++ [w⟦lev⟦d⟧⟧] := by
    rw [T.pre, successor, List.replicate_succ']
    simp [parts_append, parts]
  exact {
    same := I.input.same
    tables := by rw [I.x_len]; exact I.input.tables
    stack := {
      depth_lo := d1_lo
      depth_hi := by have := S.depth_hi; lia
      lev_len := S.lev_len
      cnt_len := by rw [cnt_len, S.cnt_len]
      desc := lowered.Desc T.below T.l_lo T.l_floor T.a_lo T.a_hi
      t_lo := by lia
      t_eq := by rw [lowered.used]; lia
      s_lo := by lia
      s_fit := by rw [lowered.usedSum]; lia
      pre := by
        rw [lowered.parts]
        apply take_prefix full
        simp only [parts_append, parts, List.length_append, List.length_replicate, List.append_nil]
        lia }
    top_lo := by have := T.l_lo; lia
    top_hi := lowered.floor T.l_floor
    settled := by intro none; lia }

theorem after (I : NextLoop w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s d t_2 s_2)
    (positive : 0 < d) {x' lev' cnt' cnt1 : List Int} {d1 d' t' s' : Int} {found : Bool}
    (lowered : Lowered (frames lev cnt (d - 1)) lev⟦d⟧ cnt⟦d⟧ (frames lev cnt1 d1))
    (R : Descended w C x x' lev lev' cnt1 cnt' d1 (t_2 + 1) (s_2 + w⟦lev⟦d⟧⟧) (lev⟦d⟧ - 1) found d' t' s') :
    (found = false →
        NextLoop w C sums minsums old_x x' old_lev lev' old_cnt cnt' v capped depth t s d' t' s') ∧
      (found = true → Advanced w C old_x x' old_lev lev' old_cnt cnt' depth t s found d' t' s') ∧
      weight (x'.length + 1) (frames lev' cnt' d') < weight (x.length + 1) (frames lev cnt d) := by
  have T := frame I positive
  have l_lo := T.l_lo
  have before := I.sum
  rw [T.sum_eq] at before
  have small : weight (x.length + 1) (added lev cnt1 lev' cnt' d1 d') < (x.length + 1) ^ lev⟦d⟧.toNat := by
    have bound := weight_lt (base := x.length + 1) R.desc (by rw [R.x_len]; lia) (by lia) (by lia)
    have successor : (lev⟦d⟧ - 1).toNat + 1 = lev⟦d⟧.toNat := by lia
    rwa [successor] at bound
  have lighter : weight (x.length + 1) (frames lev' cnt' d') < weight (x.length + 1) (frames lev cnt d) := by
    rw [R.extends_old, T.split]
    exact step_weight lowered T.a_lo small
  have sum : s' + usedSum w (frames lev' cnt' d') = s + usedSum w (frames old_lev old_cnt depth) := by
    rw [R.sum, lowered.usedSum]
    lia
  have listed : Tail w C (frames old_lev old_cnt depth) x.length (s + usedSum w (frames old_lev old_cnt depth)) [] =
      (if found then [x'] else []) ++
        Tail w C (frames lev' cnt' d') x.length (s + usedSum w (frames old_lev old_cnt depth)) [] := by
    rw [I.listed, T.split, R.extends_old]
    exact step_listed found x' T.l_lo T.a_lo lowered T.count (by lia) R.listed
  refine ⟨fun none => ?_, fun some => ?_, by rw [R.x_len]; exact lighter⟩
  · exact {
      input := I.input
      stack := R.stack
      x_len := R.x_len.trans I.x_len
      sum := sum
      listed := by
        rw [R.x_len]
        simpa [none] using listed
      lighter := by
        rw [R.x_len]
        exact Nat.le_trans (Nat.le_of_lt lighter) I.lighter }
  · exact {
      stack := R.stack
      x_len := R.x_len.trans I.x_len
      sum := sum
      listed := by
        rw [R.x_len]
        exact listed
      done := fun _ => ⟨R.done some, by rw [R.x_len]; exact Nat.lt_of_lt_of_le lighter I.lighter⟩
      exhausted := fun none => by rw [some] at none; contradiction }

theorem sum_input (I : NextLoop w C sums minsums old_x x old_lev lev old_cnt cnt v capped depth t s d t_2 s_2)
    (positive : 0 < d) (fits : ¬C⟦lev⟦d⟧⟧ < t_2 + 1) :
    SumInput C w sums capped (lev⟦d⟧ - 1) (t_2 + 1) := by
  have T := frame I positive
  have tables := I.input.tables
  exact {
    capped_eq := tables.capped_eq
    capped_small := tables.capped_small
    C_len := tables.C_len
    w_len := tables.w_len
    sums_len := tables.sums_len
    levels := tables.levels
    table := tables.sumT
    fits := tables.fits
    l_lo := by have := T.l_lo; lia
    l_hi := by have := T.l_hi; lia
    t_lo := by have := T.t_lo; lia
    t_hi := by rw [Int.sub_add_cancel]; lia }

end Partitions.NextFacts
