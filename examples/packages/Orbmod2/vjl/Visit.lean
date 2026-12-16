/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.SearchState
import Orbmod2.SeenSpec
import Mathlib.Data.List.Basic

open Vjl

namespace Orbmod2.Algorithm

variable {gens : List (List Int)} {n : Int} {out : Pairs} {rep len count : Int}
  {seen todo : List Int} {settled found : Finset (Vertex n)}
  {edges nextEdges : Vertex n → Fin gens.length → Prop}

theorem Work.reschedule (w : Work gens n out rep len count seen todo edges settled found)
    (remaining : ∀ v g, edges v g → nextEdges v g) :
    Work gens n out rep len count seen todo nextEdges settled found :=
  {w with search := ⟨w.search.seed, w.search.reached, fun v hv g h => w.search.scanned v hv g (fun p => h (remaining v g p))⟩}

theorem Work.count_bound (w : Work gens n out rep len count seen todo edges settled found) :
    count ≤ (2 : Int)^n.toNat ∧ len ≤ (2 : Int)^n.toNat := by
  rw [w.count_eq, w.length_eq]
  have card (a : Finset (Vertex n)) : a.card ≤ 2^n.toNat := by simpa only [Fintype.card_fin] using a.card_le_univ
  exact ⟨by exact_mod_cast card (settled ∪ found), by exact_mod_cast card found⟩

theorem Work.todo_count_fits (w : Work gens n out rep len count seen todo edges settled found)
    (domain : OrbitDomain gens n) : todo.length ≤ todoLimit := by
  rcases domain.todo_fits with single | fits
  · exact (w.single_queue single).trans (by decide)
  let orbit := Traversal.orbit (generator gens n) (vertex n rep)
  have subset : todo.toFinset ⊆ orbit.image (fun v => (v.val : Int)) := by
    intro p hp
    obtain ⟨lo, hi, active⟩ := w.queued p (List.mem_toFinset.mp hp)
    exact Finset.mem_image.mpr ⟨vertex n p, Traversal.mem_orbit.mpr (w.search.reached _ active), vertex_value lo.le hi⟩
  have bound := (Finset.card_le_card subset).trans Finset.card_image_le
  rw [List.toFinset_card_of_nodup w.unique] at bound
  exact bound.trans (fits _)

theorem Work.capacity (w : Work gens n out rep len count seen todo edges settled found) :
    2^n.toNat ≤ 64*seen.length := by
  have size := w.size
  by_cases small : n ≤ 6
  · have pow : 2^n.toNat ≤ 2^6 := Nat.pow_le_pow_right (by decide) (by lia)
    rw [Int.max_eq_right (by lia : n-6 ≤ 0)] at size
    simp at size
    lia
  · have split : max (n-6) 0 = n-6 := max_eq_left (by lia)
    have e : n.toNat = 6+(max (n-6) 0).toNat := by rw [split]; lia
    rw [e, Nat.pow_add]
    exact_mod_cast congrArg (fun z : Int => 64*z) size.symm |>.le

theorem Frontier.pop {cols ngens shift mask total} (f : Frontier gens cols n ngens shift mask total out rep len count seen todo)
    (nonempty : todo ≠ []) :
    Scanning gens cols n ngens shift mask total out rep len count seen todo.dropLast todo⟦(todo.length : Int)⟧
      0 0 0 (max (ngens-1) (-1)) := by
  obtain ⟨earlier, x, rfl⟩ : ∃ earlier x, todo = earlier ++ [x] :=
    ⟨_, _, (List.dropLast_append_getLast nonempty).symm⟩
  have last : (earlier ++ [x])⟦((earlier ++ [x]).length : Int)⟧ = x := by simp [idx, List.getD_eq_getElem?_getD]
  simp only [List.dropLast_concat, last]
  obtain ⟨settled, found, w⟩ := f.state
  have ⟨lo, hi, hx⟩ := w.queued x (by simp)
  have genPos : 0 < ngens := by have ne := f.setup.domain.nonempty; rw [f.setup.generator_count]; simpa using List.length_pos_iff.mpr ne
  have empty (single : gens.length = 1) : earlier = [] := by
    have atMostOne := w.single_queue single
    simp only [List.length_append, List.length_singleton] at atMostOne
    exact List.eq_nil_of_length_eq_zero (by lia)
  refine ⟨f.setup, by lia, genPos, rfl, rfl, max_eq_left (by lia), lo, hi, ⟨settled, found, ?_, hx⟩, empty⟩
  refine { w with
    unique := (List.nodup_append.mp w.unique).1
    queued := fun p hp => w.queued _ (List.mem_append_left _ hp)
    single_queue := fun single => by simp [empty single]
    search := ?_ }
  refine ⟨w.search.seed, w.search.reached, fun v hv g finished => w.search.scanned v hv g ?_⟩
  intro was
  apply finished
  rcases List.mem_append.mp was with old | popped
  · exact Or.inl old
  · exact Or.inr ⟨List.mem_singleton.mp popped, Int.natCast_nonneg _⟩

structure BitChange (before after : List Int) (y : Nat) : Prop where
  sameSize : after.length = before.length
  bits : ∀ z, Seen.marked after z = (decide (z = y) || Seen.marked before z)

private theorem marked_outside {words : List Int} {z : Nat} (outside : 64*words.length ≤ z) :
    Seen.marked words z = false := by
  simp [Seen.marked, List.getD_eq_getElem?_getD, List.getElem?_eq_none (by lia : words.length ≤ z/64)]

theorem bitChange_of_spec {before after : List Int} (oldWords : Seen.Words before) (newWords : Seen.Words after)
    {y : Int} (lo : 0 ≤ y) (hi : y < 64*before.length)
    (h : Specs.orb_inserts before after y) : BitChange before after y.toNat := by
  have size : after.length = before.length := by have := h.1; lia
  refine ⟨size, fun z => ?_⟩
  by_cases fits : z < 64*after.length
  · exact Seen.observed oldWords newWords lo h z fits
  · rw [marked_outside (by lia), marked_outside (by lia), decide_eq_false (by lia : z ≠ y.toNat)]
    rfl

private theorem still_pending (x : Vertex n) (g : Fin gens.length) (newTodo : List Int)
    (kept : ∀ v : Vertex n, pending todo v → pending newTodo v) : ∀ v h,
    remaining todo x.val g.val v h → (v = x ∧ h = g) ∨ remaining newTodo x.val (g.val+1) v h := by
  rintro v h (queued | ⟨point, next⟩)
  · exact Or.inr (Or.inl (kept v queued))
  · by_cases eq : h = g
    · exact Or.inl ⟨Fin.ext (by exact_mod_cast point), eq⟩
    · exact Or.inr (Or.inr ⟨point, by have ne : h.val ≠ g.val := fun e => eq (Fin.ext e); lia⟩)

theorem Work.visit (x : Vertex n) (g : Fin gens.length) (D : OrbitDomain gens n)
    (w : Work gens n out rep len count seen todo (remaining todo x.val g.val) settled found)
    (active : x ∈ found) (pos : 0 < x.val) (single : gens.length = 1 → todo = []) {after : List Int} (b : Bool)
    (change : BitChange seen after (generator gens n g x).val)
    (fresh : b = true ↔ Seen.marked seen (generator gens n g x).val = false) :
    let y := generator gens n g x
    let queue := if b then todo ++ [(y.val : Int)] else todo
    Work gens n out rep (if b then len+1 else len) (if b then count+1 else count) after queue
      (remaining queue x.val (g.val+1)) settled (insert y found) := by
  let y := generator gens n g x
  let queue := if b then todo ++ [(y.val : Int)] else todo
  have reached : Traversal.Reach (generator gens n) (vertex n rep) y := (w.search.reached _ active).tail ⟨g, rfl⟩
  have available : y ∉ settled := fun h => Finset.disjoint_left.mp (w.reports.disjoint_orbit D.injective w.fresh) h (Traversal.mem_orbit.mpr reached)
  have nonzero : 0 < y.val := D.nonzero_image g x pos
  have news : b = true ↔ y ∉ found := by
    rw [fresh, Bool.eq_false_iff]
    simpa [y, ← w.marked, available] using not_congr (w.marked y)
  have includes (v : Vertex n) (h : pending todo v) : pending queue v := by cases b <;> simp_all [pending, queue]
  have push (h : y ∉ found) (k : Fin gens.length) : remaining queue x.val (g.val+1) y k := by
    simp [queue, (news.mpr h), remaining, pending]
  have search := w.search.visit active g (still_pending x g queue includes) push
  have bits (v : Vertex n) : Seen.marked after v.val = true ↔ v ∈ settled ∨ v ∈ insert y found := by
    rw [change.bits, Bool.or_eq_true, decide_eq_true_eq, w.marked]
    simp only [Finset.mem_insert, Fin.val_inj]
    tauto
  have padding (z : Nat) (hz : 2^n.toNat ≤ z) : Seen.marked after z = false := by
    rw [change.bits, w.padding z hz, decide_eq_false (by have := y.isLt; lia : z ≠ y.val)]
    rfl
  have size : (after.length : Int) = (2 : Int)^(max (n-6) 0).toNat := change.sameSize ▸ w.size
  change Work _ _ _ _ _ _ after queue _ settled (insert y found)
  have existing (no : b ≠ true) : y ∈ found := Classical.byContradiction fun h => no (news.mpr h)
  have union : settled ∪ insert y found = insert y (settled ∪ found) := by ext v; simp
  refine { w with
    search := search
    marked := bits
    padding := padding
    size := size
    count_eq := ?_
    length_eq := ?_
    unique := ?_
    queued := ?_
    single_queue := fun only => by cases b <;> simp [queue, single only] }
  · by_cases hb : b = true
    · have unseen : y ∉ settled ∪ found := by simp [available, news.mp hb]
      simp [hb, union, unseen, w.count_eq]
    · simp [hb, existing hb, w.count_eq]
  · by_cases hb : b = true
    · simp [hb, news.mp hb, w.length_eq]
    · simp [hb, existing hb, w.length_eq]
  · by_cases hb : b = true
    · have notQueued : (y.val : Int) ∉ todo := fun h => (news.mp hb) (by simpa using (w.queued _ h).2.2)
      simp [queue, hb, List.nodup_append, w.unique]
      exact fun _ h e => notQueued (e ▸ h)
    · simpa [queue, hb] using w.unique
  · intro z hz
    by_cases hb : b = true
    · rw [show queue = todo ++ [(y.val : Int)] by simp [queue, hb]] at hz
      rcases List.mem_append.mp hz with old | last
      · have h := w.queued _ old
        exact ⟨h.1, h.2.1, Finset.mem_insert_of_mem h.2.2⟩
      · obtain rfl := List.mem_singleton.mp last
        exact ⟨by exact_mod_cast nonzero, by exact_mod_cast y.isLt, by simp⟩
    · have h := w.queued z (by simpa [queue, hb] using hz)
      exact ⟨h.1, h.2.1, Finset.mem_insert_of_mem h.2.2⟩

end Orbmod2.Algorithm
