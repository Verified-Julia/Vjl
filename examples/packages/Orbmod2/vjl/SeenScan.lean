/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Invariants

open Vjl Vjl.Logic Orbmod2.Seen

namespace Orbmod2.Algorithm

private theorem previous_marks {seen : List Int} {x : Int} (words : Words seen)
    (hi : x < 64 * seen.length) (h : ∀ z ∈ irange 0 x, Specs.orb_marked seen z) :
    ∀ z ≤ x.toNat, 0 ≤ x → marked seen z = true := by
  intro z hz lo
  have hit := h z (mem_irange.mpr ⟨by lia, by lia⟩)
  have limit : (z : Int) < 64 * seen.length := Int.lt_of_le_of_lt (by lia) hi
  exact (member words (by lia) limit).mp hit

private theorem remaining_mark {seen : List Int} {x : Int} (words : Words seen) (xlo : 0 ≤ x)
    (h : ∃ z, z ∈ irange (x+1) (min (64 * seen.length - 1) IntTy.u64.max) ∧ Specs.orb_marked.f seen z ∧
      ∀ k ∈ irange (x+1) (min (64 * seen.length - 1) IntTy.u64.max), k < z → Specs.orb_marked seen k) :
    ∃ z, x.toNat < z ∧ z < 64 * seen.length ∧ z < 2^64 ∧ marked seen z = false := by
  obtain ⟨z, zone, missing, _⟩ := h
  obtain ⟨lo, last⟩ := mem_irange.mp zone
  obtain ⟨cap, fits⟩ := Int.le_min.mp last
  change z ≤ 2^64 - 1 at fits
  refine ⟨z.toNat, by lia, by lia, by lia, ?_⟩
  have clear := (absent words (by lia) (by lia : z < 64 * seen.length)).mp missing
  cases eq : marked seen z.toNat <;> simp_all

theorem _find_next_after_mod2!.entry.proof : _find_next_after_mod2!.entry.Obligations := by
  vjl_auto2
  all_goals
    subst chunk_shift
    have xlo : 0 ≤ x := (show IntTy.u64.InRange x from ‹_›).1
    have cap : x < 64 * seen.length := by assumption
    have words : Words seen := by assumption
    have prior := previous_marks words cap ‹_›
    have lenhi := (show IntTy.i64.InRange (seen.length : Int) from ‹_›).2
    have imin : IntTy.i64.min ≤ 0 := by decide
    simp (disch := assumption) only [Obl, chunk_index] at *
  all_goals first
    | exact ⟨by lia, by lia⟩
    | lia
    | exact fun z hz => prior z (by lia) xlo
    | exact remaining_mark words xlo ‹_›

private theorem least_post {seen : List Int} {r : Nat} (words : Words seen) (inside : r < 64 * seen.length)
    (missing : marked seen r = false) (earlier : ∀ z < r, marked seen z = true) :
    Specs.orb_marked.f seen (r : Int) ∧ ∀ z ∈ irange 0 ((r : Int) - 1), Specs.orb_marked seen z := by
  refine ⟨(absent words (by lia) (by lia)).mpr (by simp [missing]), ?_⟩
  intro z hz
  obtain ⟨lo, hi⟩ := mem_irange.mp hz
  exact (member words lo (by lia)).mpr (earlier _ (by lia))

set_option maxHeartbeats 400000 in
theorem _find_next_after_mod2!.loop1.proof : _find_next_after_mod2!.loop1.Obligations := by
  vjl_auto2
  all_goals
    subst chunk_shift
    subst chunk_mask
    have words : Words seen := by assumption
    have lenhi := (show IntTy.i64.InRange (seen.length : Int) from ‹_›).2
    have imin : IntTy.i64.min ≤ 0 := by decide
    simp only [Obl] at *
  all_goals first
    | (have full : seen⟦i⟧ = IntTy.u64.max := by assumption
       have again := skip_full words index_lo index_hi full skipped
       obtain ⟨z, _, cap, _, absent⟩ := remaining
       have ahead := beyond_prefix again absent
       have available : i < (seen.length : Int) := by lia
       first
         | exact ⟨by lia, by lia⟩
         | lia
         | (simp only [Measure.Lt, Measure.lt, Measure.maxLength, List.length_cons, List.length_nil]
            exact ⟨by decide, Or.inl (by lia)⟩))
    | skip
  all_goals
    have nonfull : seen⟦i⟧ ≠ IntTy.u64.max := by assumption
    obtain ⟨cap, missing, earlier⟩ := select_first words index_lo index_hi nonfull skipped
    obtain ⟨witness, _, _, bound, clear⟩ := remaining
    have fits : selected seen i < 2^64 := Nat.lt_of_le_of_lt (beyond_prefix earlier clear) bound
    have old : x.toNat < selected seen i := by
      by_cases le : selected seen i ≤ x.toNat
      · exact absurd (previous _ le) (by simp [missing])
      · lia
    have word := word_range fits
    have natural : 0 ≤ (selected seen i : Int) := by lia
    have physical : (selected seen i : Int) < 64 * seen.length := by lia
    have idx : IntTy.i64.InRange ((selected seen i : Int)/64) := ⟨by lia, by lia⟩
    have successor : IntTy.i64.InRange ((selected seen i : Int)/64+1) := ⟨by lia, by lia⟩
    try simp (disch := assumption) only [machine_selected words index_lo index_hi fits,
      IntTy.wrap_eq_self, chunk_index, one_mask, Int.toNat_natCast, List.length_set] at *
  all_goals first
    | assumption
    | exact ⟨by lia, by lia⟩
    | (rw [← unchanged]; exact least_post words cap missing earlier)
    | (rw [← unchanged]
       have store := store_insert words natural physical
       simp only [Int.toNat_natCast] at store
       have valid : selected seen i / 64 < seen.length := by lia
       exact (congrArg (fun after => Specs.orb_inserts seen after
         (selected seen i : Int)) store).mpr
         (observation words (inserted_words words _ valid) natural (length_insert ..) (marked_insert valid)))

theorem _find_next_after_mod2!.Defined.proof : _find_next_after_mod2!.Defined := by
  intro _ x _ seen shift mask hx _ _ _ _ _ hi
  constructor
  · intro z hz _
    obtain ⟨lo, last⟩ := mem_irange.mp hz
    exact defined lo (by lia)
  · intro _ z hz _
    obtain ⟨first, last⟩ := mem_irange.mp hz
    have xlo : 0 ≤ x := hx.1
    exact defined (by lia) (Int.lt_of_le_of_lt (Int.le_trans last (Int.min_le_left ..)) (by lia))

theorem _find_next_after_mod2!.Satisfiable.proof : _find_next_after_mod2!.Satisfiable := by
  refine ⟨_, oneHeap, 0, 0, [1], 6, 63, rfl, (by decide : IntTy.u64.InRange 0), oneHeap_view,
    (by decide : IntTy.i64.InRange 6), (by decide : IntTy.u64.InRange 63),
    rfl, rfl, by decide, ?_, 1, mem_irange.mpr ⟨by decide, by decide⟩, ?_, ?_⟩
  · intro z hz
    have range := mem_irange.mp hz
    have zero : z = 0 := by lia
    subst z
    decide
  · decide
  · intro z hz smaller
    have lo := (mem_irange.mp hz).1
    lia

end Orbmod2.Algorithm
