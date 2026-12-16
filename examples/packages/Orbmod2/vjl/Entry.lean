/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Domain
import Orbmod2.Invariants

open Vjl Vjl.Logic

namespace Orbmod2.Algorithm

private theorem pow_two_mono {a b : Nat} (h : a ≤ b) : (2 : Int)^a ≤ (2 : Int)^b := by
  exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) h

private theorem entry_shift {e : Int} (lo : 0 ≤ e) (hi : e ≤ 63) :
    IntTy.u128.wrap (BitOp.apply .u128 .shl 1 (IntTy.u64.wrap e)) = (2 : Int)^e.toNat := by
  have count : IntTy.u64.InRange e := inRange_u64.mpr ⟨lo, by lia⟩
  rw [IntTy.wrap_eq_self count]
  change IntTy.u128.wrap (if 0 ≤ e ∧ e < 128 then 1 * 2^e.toNat else 0) = _
  rw [if_pos (by lia), one_mul]
  apply IntTy.wrap_eq_self
  exact ⟨Int.le_of_lt (Int.pow_pos (by decide)), le_trans (pow_two_mono (by lia : e.toNat ≤ 63)) (by decide)⟩

private theorem zeros_slot (chunks j : Nat) : (List.replicate chunks (0 : Int)).getD j 0 = 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split <;> rfl

private theorem initial_marked (chunks : Nat) (pos : 0 < chunks) (z : Nat) :
    Seen.marked ((List.replicate chunks (0 : Int)).set 0 1) z = decide (z = 0) := by
  have first : Seen.insert (List.replicate chunks 0) 0 = (List.replicate chunks 0).set 0 1 := by
    unfold Seen.insert
    rw [zeros_slot]
    rfl
  rw [← first, Seen.marked_insert (by simpa using pos)]
  rw [Seen.marked, zeros_slot]
  simp

private theorem initial_frontier (gens : List (List Int)) (n : Int) :
    ∃ settled found, Work gens n [] 0 1 1
      ((List.replicate ((2 : Int)^(max (n-6) 0).toNat).toNat 0).set 0 1)
      [] (fun v _ => pending [] v) settled found := by
  have positive : 0 < (2 : Int)^(max (n-6) 0).toNat := Int.pow_pos (by decide)
  exact ⟨∅, {vertex n 0}, Work.initial gens n (initial_marked _ (by lia))
    (by simpa only [List.length_set, List.length_replicate] using Int.toNat_of_nonneg positive.le)⟩

private theorem chunk_exponent {n : Int} (hi : n ≤ 63) :
    0 ≤ max (n-6) 0 ∧ max (n-6) 0 ≤ 57 :=
  ⟨le_max_right .., max_le (by lia) (by decide)⟩

private theorem chunk_bounds {n : Int} (hi : n ≤ 63) :
    0 < (2 : Int)^(max (n-6) 0).toNat ∧ (2 : Int)^(max (n-6) 0).toNat ≤ 2^60-1 := by
  have limit := (chunk_exponent hi).2
  exact ⟨Int.pow_pos (by decide), (pow_two_mono (by lia : (max (n-6) 0).toNat ≤ 57)).trans (by decide)⟩

theorem orbmod2.entry.proof : orbmod2.entry.Obligations := by
  vjl_vc
  all_goals simp only [Obl]
  all_goals try decide
  case «orbmod2.entry.pre._pack_linear_generators_mod2__type_u64__vec_Nemo_ZZMatrix» =>
    exact (domain_of_input ‹orbmod2.requires _ gens›).toMatrixInput
  all_goals
    have domain : OrbitDomain gens x := by rw [‹x = dimension gens›]; exact domain_of_input ‹_›
    have lo := domain.dimension_lo
    have hi := domain.dimension_hi
    have exponent := chunk_exponent hi
    first | exact absurd lo ‹¬0 ≤ x› | exact absurd exponent.1 ‹¬0 ≤ max (x-6) 0› | skip
  all_goals
    have chunkShift := entry_shift exponent.1 (exponent.2.trans (by decide))
    have pointShift := entry_shift lo hi
    try simp only [chunkShift, pointShift, List.length_replicate]
  case «orbmod2.entry.inv.loop1» =>
    exact ⟨⟨domain, ‹PackedColumns gens x _›, rfl, rfl, rfl, rfl⟩, initial_frontier gens x⟩
  all_goals
    have bounds := chunk_bounds hi
    have intLo : IntTy.i64.min ≤ -63 := by decide
    have intHi : (2^60-1 : Int) ≤ IntTy.i64.max := by decide
    first | exact bounds.2 | exact bounds.1.le | exact ⟨by decide, by lia⟩ | constructor <;> lia

end Orbmod2.Algorithm
