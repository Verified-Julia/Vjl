/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Visit
import Orbmod2.Partition

open Vjl

namespace Orbmod2.Algorithm

structure Recorded (gens : List (List Int)) (n : Int) (out : Pairs) (rep count : Int)
    (seen : List Int) (visited : Finset (Vertex n)) : Prop where
  reports : Traversal.Settled (generator gens n) (representatives n out) visited
  through : ∀ v ≤ vertex n rep, v ∈ visited
  bits : ∀ v : Vertex n, Seen.marked seen v.val = true ↔ v ∈ visited
  padding : ∀ z, 2^n.toNat ≤ z → Seen.marked seen z = false
  capacity : 2^n.toNat ≤ 64*seen.length
  words : (seen.length : Int) = (2 : Int)^(max (n-6) 0).toNat
  total : count = (visited.card : Int)
  rep_lo : 0 ≤ rep
  rep_hi : rep < (2 : Int)^n.toNat
  encoded : ∀ p ∈ out, 0 ≤ p.1 ∧ 0 ≤ p.2.1 ∧ p.2.1 < (2 : Int)^n.toNat

variable {gens : List (List Int)} {n : Int} {out : Pairs} {rep len count : Int} {seen : List Int}
  {visited : Finset (Vertex n)}

theorem Frontier.record {cols ngens shift mask total} (f : Frontier gens cols n ngens shift mask total
    out rep len count seen []) : ∃ v, Recorded gens n (out ++ [(len, rep, ())]) rep count seen v := by
  obtain ⟨prior, found, w⟩ := f.state
  obtain ⟨_, settled⟩ := w.closed f.setup.domain (by simp [pending])
  have newReports : Traversal.Settled (generator gens n) (representatives n (out ++ [(len, rep, ())]))
      (prior ∪ found) := by simpa [representatives, w.length_eq] using settled
  refine ⟨prior ∪ found, newReports, ?_, ?_, w.padding, w.capacity, w.size, w.count_eq, w.rep_lo, w.rep_hi, ?_⟩
  · exact settled.earlier (found.card, vertex n rep) (by simp)
  · intro v
    simpa only [Finset.mem_union] using w.marked v
  · intro p hp
    rcases List.mem_append.mp hp with old | new
    · exact w.encoded p old
    · obtain rfl := List.mem_singleton.mp new
      exact ⟨w.length_eq ▸ Int.natCast_nonneg _, w.rep_lo, w.rep_hi⟩

theorem Recorded.length_fits (r : Recorded gens n out rep count seen visited) (domain : OrbitDomain gens n) :
    (out.length : Int) ≤ (resultLimit : Int) := by
  have fits := le_trans r.reports.length_le_minima domain.result_fits
  simpa only [representatives, List.length_map] using Int.ofNat_le.mpr fits

theorem Recorded.full (r : Recorded gens n out rep count seen visited) (done : count = (2 : Int)^n.toNat) :
    visited = Finset.univ := by
  apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
  rw [Finset.card_univ, show Fintype.card (Vertex n) = 2^n.toNat by simp [Vertex]]
  have card : (visited.card : Int) = (↑(2^n.toNat : Nat) : Int) := r.total.symm.trans done
  exact (Int.ofNat_inj.mp card).ge

theorem Recorded.complete (r : Recorded gens n out rep count seen visited) (domain : OrbitDomain gens n)
    (words : Seen.Words seen) (done : count = (2 : Int)^n.toNat) : _check_seen_mod2.requires seen n 6 := by
  refine ⟨rfl, ⟨domain.dimension_lo, domain.dimension_hi⟩, r.words,
    (Seen.complete_iff words domain.dimension_lo).mpr ?_⟩
  intro z _
  by_cases inSpace : z < 2^n.toNat
  · have mark := (r.bits (⟨z, inSpace⟩ : Vertex n)).mpr (r.full done ▸ Finset.mem_univ _)
    simpa only [decide_eq_true inSpace] using mark
  · simpa only [decide_eq_false inSpace] using r.padding z (le_of_not_gt inSpace)

theorem Recorded.missing (r : Recorded gens n out rep count seen visited) (unfinished : count ≠ (2 : Int)^n.toNat) :
    ∃ v : Vertex n, v ∉ visited := by
  classical
  by_contra! h
  have all : visited = Finset.univ := Finset.eq_univ_of_forall h
  exact unfinished (by simp [r.total, all, Vertex])

theorem Recorded.scan (r : Recorded gens n out rep count seen visited) (domain : OrbitDomain gens n)
    (words : Seen.Words seen) (unfinished : count ≠ (2 : Int)^n.toNat) : _find_next_after_mod2!.requires rep seen 6 63 := by
  have capacity : ((2 : Int)^n.toNat) ≤ 64*(seen.length : Int) := by exact_mod_cast r.capacity
  have old := vertex_value r.rep_lo r.rep_hi
  have markedThrough (z : Int) (hz : z ∈ irange 0 rep) : Specs.orb_marked seen z := by
    obtain ⟨lo, last⟩ := mem_irange.mp hz
    have valid := vertex_value (n := n) lo (Int.lt_of_le_of_lt last r.rep_hi)
    have prior : vertex n z ≤ vertex n rep := by
      apply Int.ofNat_le.mp
      simpa only [valid, old] using last
    apply (Seen.member words lo (lt_of_le_of_lt last (lt_of_lt_of_le r.rep_hi capacity))).mpr
    have marked := (r.bits _).mpr (r.through _ prior)
    have eq : (vertex n z).val = z.toNat := by lia
    simpa only [eq] using marked
  refine ⟨rfl, rfl, lt_of_lt_of_le r.rep_hi capacity, markedThrough, ?_⟩
  let indices := irange (rep+1) (min (64*(seen.length : Int)-1) IntTy.u64.max)
  let clear (z : Int) := !Seen.marked seen z.toNat
  have inside (z : Int) (hz : z ∈ indices) : 0 ≤ z ∧ z < 64*(seen.length : Int) := by
    obtain ⟨lo, last⟩ := mem_irange.mp hz
    have bound := Int.le_trans last (Int.min_le_left ..)
    have := r.rep_lo
    exact ⟨by lia, by lia⟩
  have some : ∃ z ∈ indices, clear z = true := by
    obtain ⟨v, missing⟩ := r.missing unfinished
    have above : vertex n rep < v := lt_of_not_ge (fun le => missing (r.through v le))
    have higher : rep < (v.val : Int) := by
      rw [← old]
      exact Int.ofNat_lt.mpr above
    have fit : (v.val : Int) < (2 : Int)^63 := by
      exact_mod_cast lt_of_lt_of_le v.isLt (Nat.pow_le_pow_right (by decide : 0 < 2) (by have := domain.dimension_hi; lia))
    have vhi : (v.val : Int) < (2 : Int)^n.toNat := by exact_mod_cast v.isLt
    refine ⟨v.val, mem_irange.mpr ⟨by lia, Int.le_min.mpr ⟨by lia, ?_⟩⟩, ?_⟩
    · change (v.val : Int) ≤ 2^64-1
      lia
    · have h := Bool.eq_false_iff.mpr (fun hit => missing ((r.bits v).mp hit))
      simp [clear, h]
  obtain ⟨z, hz, missing, first⟩ := first_true some
  obtain ⟨lo, hi⟩ := inside z hz
  refine ⟨z, hz, (Seen.absent words lo hi).mpr (by simpa [clear] using missing), ?_⟩
  intro k hk earlier
  obtain ⟨klo, khi⟩ := inside k hk
  exact (Seen.member words klo khi).mpr (by simpa [clear] using first k hk earlier)

theorem Recorded.restart {after : List Int} {q : Int} (r : Recorded gens n out rep count seen visited)
    (oldWords : Seen.Words seen) (newWords : Seen.Words after) (unfinished : count ≠ (2 : Int)^n.toNat)
    (scan : _find_next_after_mod2!.ensures rep seen after 6 63 q) :
    Work gens n out q 1 (count+1) after [q] (fun v _ => pending [q] v) visited {vertex n q} := by
  obtain ⟨⟨higher, endPt⟩, ⟨absent, previous⟩, updates⟩ := scan
  have size := updates.1
  have positive : 0 < q := Int.lt_of_le_of_lt r.rep_lo higher
  have physical : q < 64*(seen.length : Int) := by rw [size] at endPt; exact endPt
  have changed := bitChange_of_spec oldWords newWords positive.le physical updates
  have earlier (v : Vertex n) (before : (v.val : Int) < q) : v ∈ visited := by
    have hit := previous (v.val : Int) (mem_irange.mpr ⟨by lia, by lia⟩)
    exact (r.bits v).mp ((Seen.member oldWords (Int.natCast_nonneg _) (Int.lt_trans before physical)).mp hit)
  obtain ⟨missing, outside⟩ := r.missing unfinished
  have ceiling : q ≤ (missing.val : Int) := le_of_not_gt (fun lower => outside (earlier _ lower))
  have inSpace : q < (2 : Int)^n.toNat := Int.lt_of_le_of_lt ceiling (by exact_mod_cast missing.isLt)
  have value := vertex_value positive.le inSpace
  have asNat : (vertex n q).val = q.toNat := by lia
  have fresh : vertex n q ∉ visited := by
    intro old
    have mark := (r.bits _).mpr old
    rw [asNat] at mark
    exact ((Seen.absent oldWords positive.le physical).mp absent) mark
  have least (v : Vertex n) (lt : v < vertex n q) : v ∈ visited := by
    apply earlier
    rw [← value]
    exact Int.ofNat_lt.mpr lt
  have search : Traversal.Search (generator gens n) (vertex n q) {vertex n q} (fun v _ => pending [q] v) := by
    refine ⟨by simp, ?_, ?_⟩
    · intro v hv
      obtain rfl := Finset.mem_singleton.mp hv
      exact .refl
    · intro v hv g done
      obtain rfl := Finset.mem_singleton.mp hv
      exact (done (List.mem_singleton.mpr value)).elim
  refine ⟨r.reports, search, least, fresh, ?_, ?_, ?_, ?_, by simp, positive.le, inSpace, by simp, ?_, r.encoded,
    fun _ => le_rfl⟩
  · intro v
    rw [changed.bits, Bool.or_eq_true, decide_eq_true_eq, ← asNat, Fin.val_inj, r.bits]
    simp [or_comm]
  · intro z hz
    rw [changed.bits, r.padding z hz, decide_eq_false (show z ≠ q.toNat by
      rw [← asNat]
      exact (lt_of_lt_of_le (vertex n q).isLt hz).ne')]
    rfl
  · simpa only [changed.sameSize] using r.words
  · rw [r.total, Finset.union_singleton, Finset.card_insert_of_notMem fresh, Nat.cast_add, Nat.cast_one]
  · intro y hy
    obtain rfl := List.mem_singleton.mp hy
    exact ⟨positive, inSpace, by simp⟩

end Orbmod2.Algorithm
