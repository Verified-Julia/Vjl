/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Logic.Relation

namespace Orbmod2.Traversal

variable {V G : Type*}

def Edge (act : G → V → V) (x y : V) : Prop := ∃ g, act g x = y

abbrev Reach (act : G → V → V) := Relation.ReflTransGen (Edge act)

noncomputable def orbit [Fintype V] (act : G → V → V) (r : V) : Finset V := by
  classical
  exact Finset.univ.filter (Reach act r)

@[simp] theorem mem_orbit [Fintype V] {act : G → V → V} {r x : V} :
    x ∈ orbit act r ↔ Reach act r x := by classical simp [orbit]

theorem reach_symmetric [Fintype V] [DecidableEq V] {act : G → V → V} (injective : ∀ g, Function.Injective (act g))
    {x y : V} (path : Reach act x y) : Reach act y x := by
  let back := orbit act y
  have forward (g : G) : back.image (act g) ⊆ back := by
    rintro z hz
    obtain ⟨w, hw, rfl⟩ := Finset.mem_image.mp hz
    exact mem_orbit.mpr ((mem_orbit.mp hw).tail ⟨g, rfl⟩)
  have stable (g : G) : back.image (act g) = back :=
    Finset.eq_of_subset_of_card_le (forward g) (by rw [Finset.card_image_of_injective _ (injective g)])
  have reverse_edge {u v : V} (edge : Edge act u v) (hv : v ∈ back) : u ∈ back := by
    obtain ⟨g, rfl⟩ := edge
    rw [← stable g] at hv
    obtain ⟨w, hw, he⟩ := Finset.mem_image.mp hv
    exact injective g he ▸ hw
  have pull {u v : V} (p : Reach act u v) : v ∈ back → u ∈ back := by
    induction p with
    | refl => exact id
    | tail _ edge ih => exact fun hv => ih (reverse_edge edge hv)
  exact mem_orbit.mp (pull path (mem_orbit.mpr .refl))

structure Search (act : G → V → V) (rep : V) (found : Finset V) (pending : V → G → Prop) : Prop where
  seed : rep ∈ found
  reached : ∀ x ∈ found, Reach act rep x
  scanned : ∀ x ∈ found, ∀ g, ¬pending x g → act g x ∈ found

namespace Search

variable {act : G → V → V} {r : V} {found : Finset V} {pending pending' : V → G → Prop}

theorem start (act : G → V → V) (r : V) : Search act r {r} (fun x _ => x = r) := by
  refine ⟨by simp, ?_, by simp⟩
  intro x hx
  obtain rfl := Finset.mem_singleton.mp hx
  exact .refl

theorem fixed (act : G → V → V) (r : V) (fixed : ∀ g, act g r = r) :
    Search act r {r} (fun _ _ => False) := by
  refine ⟨by simp, ?_, ?_⟩
  · intro x hx
    obtain rfl := Finset.mem_singleton.mp hx
    exact .refl
  · simpa using fixed

theorem visit [DecidableEq V] (s : Search act r found pending) {x : V} (hx : x ∈ found) (g : G)
    (remaining : ∀ v h, pending v h → (v = x ∧ h = g) ∨ pending' v h)
    (enqueued : act g x ∉ found → ∀ h, pending' (act g x) h) :
    Search act r (insert (act g x) found) pending' := by
  refine ⟨Finset.mem_insert_of_mem s.seed, ?_, ?_⟩
  · intro v hv
    rcases Finset.mem_insert.mp hv with rfl | old
    · exact (s.reached _ hx).tail ⟨g, rfl⟩
    · exact s.reached _ old
  · intro v hv h finished
    have old : v ∈ found := by
      rcases Finset.mem_insert.mp hv with rfl | old
      · exact Classical.byContradiction fun fresh => finished (enqueued fresh h)
      · exact old
    by_cases queued : pending v h
    · rcases remaining v h queued with ⟨rfl, rfl⟩ | unfinished
      · exact Finset.mem_insert_self _ _
      · exact (finished unfinished).elim
    · exact Finset.mem_insert_of_mem (s.scanned _ old h queued)

theorem complete [Fintype V] (s : Search act r found pending) (empty : ∀ x g, ¬pending x g) :
    found = orbit act r := by
  ext x
  rw [mem_orbit]
  refine ⟨s.reached x, ?_⟩
  intro path
  induction path with
  | refl => exact s.seed
  | tail _ edge ih =>
    obtain ⟨g, rfl⟩ := edge
    exact s.scanned _ ih _ (empty _ g)

end Search

variable [Fintype V] [LinearOrder V]

noncomputable def minima (act : G → V → V) : Finset V := by
  classical
  exact Finset.univ.filter (fun v => ∀ w ∈ orbit act v, v ≤ w)

@[simp] theorem mem_minima {act : G → V → V} {v : V} :
    v ∈ minima act ↔ ∀ w ∈ orbit act v, v ≤ w := by classical simp [minima]

structure Settled (act : G → V → V) (pairs : List (Nat × V)) (seen : Finset V) : Prop where
  correct : ∀ p ∈ pairs, p.1 = (orbit act p.2).card ∧ ∀ x ∈ orbit act p.2, p.2 ≤ x
  ordered : pairs.Pairwise (fun p q => p.2 < q.2)
  covered : ∀ x, x ∈ seen ↔ ∃ p ∈ pairs, Reach act p.2 x
  earlier : ∀ p ∈ pairs, ∀ x ≤ p.2, x ∈ seen

namespace Settled

variable {act : G → V → V} {pairs : List (Nat × V)} {seen : Finset V}

theorem empty (act : G → V → V) : Settled act [] ∅ := by
  constructor <;> simp

theorem disjoint_orbit (s : Settled act pairs seen) (injective : ∀ g, Function.Injective (act g))
    {r : V} (fresh : r ∉ seen) : Disjoint seen (orbit act r) := by
  refine Finset.disjoint_left.mpr ?_
  intro x hx hrx
  obtain ⟨p, hp, path⟩ := (s.covered x).mp hx
  exact fresh ((s.covered r).mpr ⟨p, hp, path.trans (reach_symmetric injective (mem_orbit.mp hrx))⟩)

theorem record (s : Settled act pairs seen) {r : V} (fresh : r ∉ seen)
    (least : ∀ x < r, x ∈ seen) (disjoint : Disjoint seen (orbit act r)) :
    Settled act (pairs ++ [((orbit act r).card, r)]) (seen ∪ orbit act r) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro p hp
    rcases List.mem_append.mp hp with old | new
    · exact s.correct _ old
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨rfl, fun x hx => le_of_not_gt fun h => Finset.disjoint_left.mp disjoint (least x h) hx⟩
  · apply List.pairwise_append.mpr
    refine ⟨s.ordered, by simp, ?_⟩
    intro p hp q hq
    obtain rfl := List.mem_singleton.mp hq
    exact lt_of_not_ge fun h => fresh (s.earlier p hp r h)
  · intro x
    simp [s.covered x]
  · intro p hp x hx
    rcases List.mem_append.mp hp with old | new
    · exact Finset.mem_union_left _ (s.earlier p old x hx)
    · obtain rfl := List.mem_singleton.mp new
      rcases lt_or_eq_of_le hx with h | rfl
      · exact Finset.mem_union_left _ (least x h)
      · exact Finset.mem_union_right _ (mem_orbit.mpr .refl)

theorem length_le_minima (s : Settled act pairs seen) : pairs.length ≤ (minima act).card := by
  have ascending : (pairs.map Prod.snd).Pairwise (· < ·) := List.pairwise_map.mpr s.ordered
  have unique : (pairs.map Prod.snd).Nodup := ascending.imp fun h => ne_of_lt h
  have subset : (pairs.map Prod.snd).toFinset ⊆ minima act := by
    intro r hr
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hr)
    exact mem_minima.mpr (s.correct _ hp).2
  simpa only [List.toFinset_card_of_nodup unique, List.length_map] using Finset.card_le_card subset

end Settled

end Orbmod2.Traversal
