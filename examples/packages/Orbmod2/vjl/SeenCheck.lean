/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Orbmod2.Invariants

open Vjl Vjl.Logic Orbmod2.Seen

namespace Orbmod2.Algorithm

private theorem shift_one {t : IntTy} {k : Int} (lo : 0 ≤ k) (width : k < (t.bits : Int))
    (shift : IntTy.u64.InRange k) (fits : t.InRange (2^k.toNat)) :
    t.wrap (BitOp.apply t .shl 1 (IntTy.u64.wrap k)) = 2^k.toNat := by
  rw [IntTy.wrap_eq_self shift]
  have inside : 0 ≤ k ∧ k < (t.bits : Int) := ⟨lo, width⟩
  simp only [BitOp.apply, if_pos inside, Int.one_mul, IntTy.wrap_eq_self fits]

private theorem small_word {seen : List Int} {n : Int} (words : Words seen) (lo : 0 ≤ n) (small : n < 6)
    (complete : Complete seen n) (shape : (seen.length : Int) = 2^(max (n-6) 0).toNat) :
    seen⟦1⟧ = ((2^(2^n.toNat) - 1 : Nat) : Int) ∧ seen.length = 1 := by
  have size : seen.length = 1 := by
    rw [Int.max_eq_right (by lia : n - 6 ≤ 0)] at shape
    change (seen.length : Int) = 1 at shape
    lia
  have count : 2^n.toNat < 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by lia : n.toNat < 6)
  have bits := (complete_iff words lo).mp complete
  refine ⟨word_eq_mask words (j := 0) (by lia) (Nat.le_of_lt count) (fun b hb => ?_), size⟩
  simpa only [Nat.mul_zero, Nat.zero_add] using bits b (by lia)

private theorem shape_large {seen : List Int} {n : Int} (hn : 6 ≤ n)
    (shape : (seen.length : Int) = 2 ^ (max (n-6) 0).toNat) : 64 * seen.length = 2 ^ n.toNat := by
  rw [Int.max_eq_left (by lia)] at shape
  have len : seen.length = 2^(n-6).toNat := by
    exact_mod_cast shape
  rw [len, show n.toNat = 6 + (n-6).toNat by lia, Nat.pow_add]

private theorem full_grid {seen : List Int} {n : Int} (words : Words seen) (hn : 6 ≤ n)
    (complete : Complete seen n) (shape : (seen.length : Int) = 2 ^ (max (n-6) 0).toNat) :
    ∀ j < seen.length, seen.getD j 0 = IntTy.u64.max := by
  have total := shape_large hn shape
  have bits := (complete_iff words (by lia)).mp complete
  intro j hj
  apply (full_word words hj).mpr
  intro b hb
  have inside : 64*j+b < 64*seen.length := by lia
  simpa only [decide_eq_true (show 64*j+b < 2^n.toNat by lia)] using bits _ inside

theorem _check_seen_mod2.entry.proof : _check_seen_mod2.entry.Obligations := by
  vjl_auto2
  all_goals
    subst chunk_shift
    have words : Words seen := by assumption
    have lo : 0 ≤ n := by assumption
    have complete : Complete seen n := by assumption
    have shape : (seen.length : Int) = 2^(max (n-6) 0).toNat := by assumption
    simp only [Obl] at *
  all_goals first
    | (have large : 6 ≤ n := by lia
       have cells := full_grid words large complete shape
       first | exact cells | exact cells 0 (by lia))
    | skip
  all_goals
    have small : n < 6 := by assumption
    have used : 2^n.toNat < 64 := Nat.pow_lt_pow_right (by decide : 1 < 2) (by lia : n.toNat < 6)
    have base : 0 < 2^n.toNat := Nat.pow_pos (by decide)
    have endpoint := Nat.pow_lt_pow_right (by decide : 1 < 2) used
    obtain ⟨pattern, size⟩ := small_word words lo small complete shape
    have ns : IntTy.u64.InRange n := by change 0 ≤ n ∧ n ≤ 2^64-1; lia
    have smallPower : (2 : Int)^n.toNat < 64 := by exact_mod_cast used
    have ci : IntTy.i64.InRange (2^n.toNat : Int) := by
      change -(2^63 : Int) ≤ _ ∧ _ ≤ 2^63-1
      exact ⟨le_trans (by decide : -(2^63 : Int) ≤ 0) (Int.pow_nonneg (by decide)),
             le_trans (Int.le_of_lt smallPower) (by decide)⟩
    have cu := word_range (v := 2^n.toNat) (by lia)
    have eu := word_range endpoint
    have cast (j : Nat) : ((2^j : Nat) : Int) = 2^j := by simp
    rw [cast] at cu eu
    have first := shift_one (t := .i64) lo (by change n < 64; lia) ns ci
    have tu : ((2 : Int)^n.toNat).toNat = (2 : Nat)^n.toNat := by rw [← cast, Int.toNat_natCast]
    have second : IntTy.u64.wrap (BitOp.apply .u64 .shl 1 (IntTy.u64.wrap (2^n.toNat))) =
        2^(2^n.toNat : Nat) := by
      rw [shift_one (by rw [← cast]; lia) (by change _ < 64; rw [← cast]; lia) cu (by simpa only [tu] using eu), tu]
    have result : seen⟦1⟧ = (2^(2^n.toNat : Nat) : Int) - 1 := by
      rw [pattern, Int.natCast_sub (Nat.one_le_pow _ _ (by decide)), cast]
      rfl
    have bound := eu.2
    change (2^(2^n.toNat : Nat) : Int) ≤ 2^64 - 1 at bound
    have positive : (0 : Int) < 2^(2^n.toNat : Nat) := Int.pow_pos (by decide)
    simp only [first, second] at *
  all_goals first
    | (vjl_unwrap; exact result)
    | exact ⟨by lia, by lia⟩

theorem _check_seen_mod2.loop1.proof : _check_seen_mod2.loop1.Obligations := by
  vjl_auto2
  all_goals subst x_iter
  case «_check_seen_mod2.loop1.overflow.add(x_next)» =>
    have mx : max (n-6) 0 ≤ 57 := Int.max_le.mpr ⟨by lia, by decide⟩
    have power : (max (n-6) 0).toNat ≤ 57 := by lia
    have bound : (2 : Int)^(max (n-6) 0).toNat ≤ (2 : Int)^57 := by
      exact_mod_cast Nat.pow_le_pow_right (by decide : 0 < 2) power
    change -(2^63 : Int) ≤ _ ∧ _ ≤ 2^63-1
    lia
  case «_check_seen_mod2.loop1.inv.loop1.current» =>
    exact full _ (by lia)

theorem _check_seen_mod2.Defined.proof : _check_seen_mod2.Defined := by
  intro _ _ seen n _ _ _ _ _ range _ z hz _
  obtain ⟨lo, last⟩ := mem_irange.mp hz
  exact ⟨defined lo (by lia), range.1⟩

theorem _check_seen_mod2.Satisfiable.proof : _check_seen_mod2.Satisfiable := by
  refine ⟨_, oneHeap, 0, [1], 0, 6, rfl, oneHeap_view,
    (by decide : IntTy.i64.InRange 0), (by decide : IntTy.i64.InRange 6),
    rfl, ⟨by decide, by decide⟩, by decide, ?_⟩
  apply (complete_iff oneHeap_view.2.1 (by decide : (0 : Int) ≤ 0)).mpr
  intro z hz
  have small : z < 64 := by simpa using hz
  simp only [marked, Nat.div_eq_of_lt small, Nat.mod_eq_of_lt small]
  change (1 : Nat).testBit z = decide (z < 1)
  rw [show (1 : Nat) = 2^0 by rfl, Nat.testBit_two_pow]
  simp [eq_comm]

end Orbmod2.Algorithm
