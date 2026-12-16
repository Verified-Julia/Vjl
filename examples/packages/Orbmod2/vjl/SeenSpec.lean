/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Orbmod2.Algorithm
import Orbmod2.Seen
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace Orbmod2.Seen

theorem defined {seen : List Int} {z : Int} (lo : 0 ≤ z) (hi : z < 64 * seen.length) :
    Algorithm.Specs.orb_marked.d seen z := by
  unfold Algorithm.Specs.orb_marked.d
  rw [Int.tdiv_eq_ediv_of_nonneg lo]
  exact ⟨by lia, by lia⟩

theorem member {seen : List Int} (words : Words seen) {z : Int} (lo : 0 ≤ z)
    (hi : z < 64 * seen.length) : Algorithm.Specs.orb_marked seen z ↔ marked seen z.toNat = true :=
  (and_iff_right (defined lo hi)).trans (spec_bit words lo hi)

theorem absent {seen : List Int} (words : Words seen) {z : Int} (lo : 0 ≤ z)
    (hi : z < 64 * seen.length) : Algorithm.Specs.orb_marked.f seen z ↔ ¬ marked seen z.toNat = true :=
  (and_iff_right (defined lo hi)).trans (not_congr (spec_bit words lo hi))

theorem readValue {seen : List Int} (words : Words seen) {z : Int} (lo : 0 ≤ z)
    (hi : z < 64 * seen.length) : Algorithm.Specs.orb_marked.value seen z = marked seen z.toNat := by
  change decide (Algorithm.Specs.orb_marked seen z) = _
  simp [member words lo hi]

def oneHeap : Heap := [.vec [.int .u64 1] (.int .u64)]

theorem oneHeap_view : IsVec oneHeap 0 (View.int .u64).enc (View.int .u64).ok [1] (.int .u64) := by
  refine ⟨rfl, ?_, by decide⟩
  intro x hx
  rw [List.mem_singleton.mp hx]
  exact (by decide : IntTy.u64.InRange 1)

theorem observation {before after : List Int} (oldWords : Words before) (newWords : Words after)
    {x : Int} (xlo : 0 ≤ x) (len : after.length = before.length)
    (changed : ∀ z, marked after z = (decide (z = x.toNat) || marked before z)) :
    Algorithm.Specs.orb_inserts before after x := by
  refine ⟨by rw [len], ?_⟩
  intro z hz
  obtain ⟨lo, last⟩ := mem_irange.mp hz
  have hi : z < 64 * after.length := by lia
  have oldhi : z < 64 * before.length := by simpa [len] using hi
  refine ⟨defined lo hi, fun _ => defined lo oldhi, ?_⟩
  rw [readValue newWords lo hi, changed]
  have coincides : z.toNat = x.toNat ↔ z = x := by lia
  simp [member oldWords lo oldhi, coincides]

theorem observed {before after : List Int} (oldWords : Words before) (newWords : Words after)
    {x : Int} (xlo : 0 ≤ x) (h : Algorithm.Specs.orb_inserts before after x)
    (z : Nat) (hz : z < 64 * after.length) :
    marked after z = (decide (z = x.toNat) || marked before z) := by
  have len := h.1
  have hi : (z : Int) < 64 * ↑after.length := by lia
  have oldhi : (z : Int) < 64 * ↑before.length := by lia
  have atBit := (h.2 (z : Int) (mem_irange.mpr ⟨by lia, by lia⟩)).2.2
  rw [readValue newWords (by lia) hi] at atBit
  have same : (z : Int) = x ↔ z = x.toNat := by lia
  simpa [member oldWords (by lia) oldhi, same] using atBit

abbrev Complete (seen : List Int) (n : Int) := Algorithm.Specs.orb_complete seen n

theorem complete_iff {seen : List Int} {n : Int} (words : Words seen) (hn : 0 ≤ n) :
    Complete seen n ↔ ∀ z < 64 * seen.length, marked seen z = decide (z < 2 ^ n.toNat) := by
  have cast (z : Nat) : ((z : Int) < 2 ^ n.toNat) ↔ z < 2 ^ n.toNat := by
    change (↑z < (↑(2 : Nat) : Int)^n.toNat) ↔ _
    rw [← Int.natCast_pow, Int.ofNat_lt]
  constructor
  · intro complete z hz
    have hi : (z : Int) < 64 * seen.length := by lia
    have bit := (complete (z : Int) (mem_irange.mpr ⟨by lia, by lia⟩)).2.2
    simpa only [readValue words (by lia) hi, Int.toNat_natCast, hn, true_and, cast] using bit
  · intro bits z hz
    obtain ⟨lo, last⟩ := mem_irange.mp hz
    have hi : z < 64 * seen.length := by lia
    refine ⟨defined lo hi, hn, ?_⟩
    rw [readValue words lo hi, bits _ (by lia)]
    have same := cast z.toNat
    rw [Int.toNat_of_nonneg lo] at same
    simp only [hn, true_and, same]

structure Scan (before seen : List Int) (x i shift mask : Int) : Prop where
  unchanged : seen = before
  shift_eq : shift = 6
  mask_eq : mask = 63
  index_lo : 1 ≤ i
  index_hi : i ≤ seen.length
  previous : ∀ z ≤ x.toNat, marked seen z = true
  skipped : ∀ z < 64 * (i - 1).toNat, marked seen z = true
  remaining : ∃ z, x.toNat < z ∧ z < 64 * seen.length ∧ z < 2^64 ∧ marked seen z = false

structure Check (seen : List Int) (n : Int) (step : Int × Int × Unit) (iter : List Int) : Prop where
  complete : Complete seen n
  same : iter = seen
  full : ∀ j < seen.length, seen.getD j 0 = IntTy.u64.max
  current : step.1 = IntTy.u64.max
  position : 1 ≤ step.2.1
  bound : step.2.1 ≤ (seen.length : Int) + 1

end Orbmod2.Seen
