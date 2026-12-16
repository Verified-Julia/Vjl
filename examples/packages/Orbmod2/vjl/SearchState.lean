/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Matrices
import Orbmod2.Paths
import Orbmod2.Seen

open Vjl

namespace Orbmod2.Algorithm

abbrev Vertex (n : Int) := Fin (2 ^ n.toNat)

def vertex (n x : Int) : Vertex n := ⟨x.toNat % 2^n.toNat, Nat.mod_lt _ (Nat.two_pow_pos _)⟩

theorem vertex_value {n x : Int} (lo : 0 ≤ x) (hi : x < (2 : Int)^n.toNat) :
    ((vertex n x).val : Int) = x := by
  have fits : x.toNat < 2 ^ n.toNat := by exact_mod_cast (Int.toNat_lt lo).mpr hi
  simp [vertex, Nat.mod_eq_of_lt fits, Int.toNat_of_nonneg lo]

@[simp] theorem vertex_of_fin {n : Int} (v : Vertex n) : vertex n (v.val : Int) = v := by
  apply Fin.ext
  simp [vertex, Nat.mod_eq_of_lt v.isLt]

def generator (gens : List (List Int)) (n : Int) (g : Fin gens.length) (x : Vertex n) : Vertex n :=
  ⟨rowImage gens[g] n x.val, rowImage_lt ..⟩

@[simp] theorem generator_zero (gens : List (List Int)) (n : Int) (g : Fin gens.length) :
    generator gens n g (vertex n 0) = vertex n 0 := by
  apply Fin.ext
  simp [generator, vertex]

structure OrbitDomain (gens : List (List Int)) (n : Int) : Prop extends MatrixInput gens n where
  injective : ∀ g, Function.Injective (generator gens n g)
  result_fits : (Traversal.minima (generator gens n)).card ≤ resultLimit
  todo_fits : gens.length = 1 ∨ ∀ v, (Traversal.orbit (generator gens n) v).card ≤ todoLimit

theorem OrbitDomain.nonzero_image {gens n} (domain : OrbitDomain gens n) (g : Fin gens.length)
    (x : Vertex n) (positive : 0 < x.val) : 0 < (generator gens n g x).val := by
  apply Nat.pos_of_ne_zero
  intro zero
  have hit : generator gens n g x = vertex n 0 := Fin.ext (by simpa [vertex] using zero)
  have source := domain.injective g (hit.trans (generator_zero _ _ _).symm)
  exact positive.ne' (by simpa [vertex] using congrArg Fin.val source)

abbrev Pairs := List (Int × Int × Unit)

def representatives (n : Int) (out : Pairs) : List (Nat × Vertex n) :=
  out.map fun p => (p.1.toNat, vertex n p.2.1)

def pending (todo : List Int) {n : Int} (v : Vertex n) : Prop := (v.val : Int) ∈ todo

def remaining (todo : List Int) (scanning first : Int) {n : Int} {k : Nat}
    (v : Vertex n) (g : Fin k) : Prop := pending todo v ∨ ((v.val : Int) = scanning ∧ first ≤ (g.val : Int))

structure Work (gens : List (List Int)) (n : Int) (out : Pairs) (rep len seenCount : Int)
    (seen todo : List Int) (edges : Vertex n → Fin gens.length → Prop)
    (settled found : Finset (Vertex n)) : Prop where
  reports : Traversal.Settled (generator gens n) (representatives n out) settled
  search : Traversal.Search (generator gens n) (vertex n rep) found edges
  least : ∀ v < vertex n rep, v ∈ settled
  fresh : vertex n rep ∉ settled
  marked : ∀ v : Vertex n, Seen.marked seen v.val = true ↔ v ∈ settled ∨ v ∈ found
  padding : ∀ z, 2^n.toNat ≤ z → Seen.marked seen z = false
  size : (seen.length : Int) = (2 : Int)^(max (n-6) 0).toNat
  count_eq : seenCount = ((settled ∪ found).card : Int)
  length_eq : len = (found.card : Int)
  rep_lo : 0 ≤ rep
  rep_hi : rep < (2 : Int)^n.toNat
  unique : todo.Nodup
  queued : ∀ x ∈ todo, 0 < x ∧ x < (2 : Int)^n.toNat ∧ vertex n x ∈ found
  encoded : ∀ p ∈ out, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < (2 : Int)^n.toNat
  single_queue : gens.length = 1 → todo.length ≤ 1

theorem Work.disjoint {gens n out rep len seenCount seen todo edges settled found}
    (w : Work gens n out rep len seenCount seen todo edges settled found)
    (domain : OrbitDomain gens n) : Disjoint settled found := by
  have disjoint := w.reports.disjoint_orbit domain.injective w.fresh
  exact Finset.disjoint_left.mpr fun _ hv hf =>
    Finset.disjoint_left.mp disjoint hv (Traversal.mem_orbit.mpr (w.search.reached _ hf))

theorem Work.closed {gens n out rep len seenCount seen todo edges settled found}
    (w : Work gens n out rep len seenCount seen todo edges settled found)
    (domain : OrbitDomain gens n) (empty : ∀ x g, ¬edges x g) :
    found = Traversal.orbit (generator gens n) (vertex n rep) ∧
      Traversal.Settled (generator gens n)
        (representatives n out ++ [(found.card, vertex n rep)]) (settled ∪ found) := by
  have complete := w.search.complete empty
  refine ⟨complete, ?_⟩
  rw [complete]
  exact w.reports.record w.fresh w.least (w.reports.disjoint_orbit domain.injective w.fresh)

structure OrbitSetup (gens : List (List Int)) (cols : List Int) (n ngens shift mask total : Int) : Prop where
  domain : OrbitDomain gens n
  columns : PackedColumns gens n cols
  generator_count : ngens = gens.length
  chunk_shift : shift = 6
  chunk_mask : mask = 63
  point_count : total = (2 : Int)^n.toNat

structure Frontier (gens : List (List Int)) (cols : List Int) (n ngens shift mask total : Int)
    (out : Pairs) (rep len seenCount : Int) (seen todo : List Int) : Prop where
  setup : OrbitSetup gens cols n ngens shift mask total
  state : ∃ settled found, Work gens n out rep len seenCount seen todo
    (fun v _ => pending todo v) settled found

structure Scanning (gens : List (List Int)) (cols : List Int) (n ngens shift mask total : Int)
    (out : Pairs) (rep len seenCount : Int) (seen todo : List Int) (x i cursor first last : Int) : Prop where
  setup : OrbitSetup gens cols n ngens shift mask total
  index_lo : 0 ≤ i
  index_hi : i < ngens
  current : cursor = i
  startAt : first = 0
  endAt : last = ngens - 1
  point_lo : 0 < x
  point_hi : x < (2 : Int)^n.toNat
  state : ∃ settled found, Work gens n out rep len seenCount seen todo
    (remaining todo x i) settled found ∧ vertex n x ∈ found
  single_queue : gens.length = 1 → todo = []

theorem Work.initial (gens : List (List Int)) (n : Int) {seen : List Int}
    (bits : ∀ z, Seen.marked seen z = decide (z = 0))
    (size : (seen.length : Int) = (2 : Int)^(max (n-6) 0).toNat) :
    Work gens n [] 0 1 1 seen [] (fun v _ => pending [] v) ∅ {vertex n 0} := by
  have pos := Nat.two_pow_pos n.toNat
  refine ⟨Traversal.Settled.empty _, ?_, ?_, by simp, ?_, ?_, size, by simp, by simp, by decide, ?_,
    by simp, by simp, by simp, by simp⟩
  · simpa [pending] using Traversal.Search.fixed (generator gens n) (vertex n 0) (generator_zero gens n)
  · intro v hv
    change v.val < 0 % 2^n.toNat at hv
    simp at hv
  · intro v
    rw [bits]
    simp only [decide_eq_true_eq, Finset.notMem_empty, false_or, Finset.mem_singleton]
    constructor
    · exact fun h => Fin.ext (by simpa [vertex] using h)
    · rintro rfl
      simp [vertex]
  · intro z hz
    simp [bits, show z ≠ 0 by lia]
  · exact Int.pow_pos (by decide)

end Orbmod2.Algorithm
