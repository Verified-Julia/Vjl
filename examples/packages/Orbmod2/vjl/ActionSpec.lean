/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Orbmod2.Algorithm
import Orbmod2.Packing
import Orbmod2.Seen
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace Orbmod2.Algorithm

def populationParity (x : Int) : Int := (onesIn 64 x.toNat : Int) % 2

theorem populationParity_cases (x : Int) : populationParity x = 0 ∨ populationParity x = 1 :=
  Int.emod_two_eq _

def productPrefix (columns : List Int) (offset x k : Int) : Int :=
  Packing.pack k.toNat fun j =>
    decide (onesIn 64 (columns⟦offset + j⟧.toNat &&& x.toNat) % 2 = 1)

structure ProductLoop (columns : List Int) (offset x n i state first last res : Int) : Prop where
  lower : 0 ≤ i
  upper : i < n
  current : state = i
  startAt : first = 0
  endAt : last = n - 1
  value : res = productPrefix columns offset x i

private theorem onesIn_le (k x : Nat) : onesIn k x ≤ k := by
  induction k generalizing x with
  | zero => simp [onesIn]
  | succ k ih => rw [onesIn]; have := ih (x / 2); have := Nat.mod_lt x (by decide : 0 < 2); lia

theorem machine_population_parity {x : Int} (hx : IntTy.u64.InRange x) :
    (IntTy.i64.wrap (IntTy.u64.wrap (BitFn.apply .u64 .ones x))).tmod 2 = populationParity x := by
  have bound := onesIn_le 64 x.toNat
  have word : IntTy.u64.InRange (onesIn 64 x.toNat : Int) := inRange_u64.mpr ⟨by lia, by lia⟩
  have index : IntTy.i64.InRange (onesIn 64 x.toNat : Int) := inRange_i64.mpr ⟨by lia, by lia⟩
  change (IntTy.i64.wrap (IntTy.u64.wrap (onesIn 64 (unsignedOf .u64 x) : Int))).tmod 2 = _
  rw [Seen.unsigned_of_range hx, IntTy.wrap_eq_self word, IntTy.wrap_eq_self index,
    Int.tmod_eq_emod_of_nonneg (by lia)]
  rfl

private theorem shift_coordinate (b : Bool) {k : Nat} (fits : k < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .shl (b.toNat : Int) (IntTy.u64.wrap (k : Int))) =
      ((b.toNat <<< k : Nat) : Int) := by
  have kr : IntTy.u64.InRange (k : Int) := inRange_u64.mpr ⟨by lia, by lia⟩
  have width : (b.toNat <<< k) < 2^64 := by
    cases b
    · simp
    · simpa [Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (by decide : 1 < 2) fits
  rw [IntTy.wrap_eq_self kr]
  change IntTy.u64.wrap (if 0 ≤ (k : Int) ∧ (k : Int) < 64 then _ else 0) = _
  rw [if_pos (by lia)]
  simpa [Nat.shiftLeft_eq] using IntTy.wrap_eq_self (Seen.word_range width)

theorem append_coordinate (coordinate : Nat → Bool) {k : Nat} (fits : k < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .or (Packing.pack k coordinate : Int)
      (IntTy.u64.wrap (BitOp.apply .u64 .shl ((coordinate k).toNat : Int) (IntTy.u64.wrap (k : Int))))) =
    (Packing.pack (k+1) coordinate : Int) := by
  have low := Nat.lt_trans (Packing.pack_lt k coordinate) (Nat.pow_lt_pow_right (by decide : 1 < 2) fits)
  have high : (coordinate k).toNat <<< k < 2^64 := by
    cases coordinate k
    · simp
    · simpa [Nat.shiftLeft_eq] using Nat.pow_lt_pow_right (by decide : 1 < 2) fits
  rw [shift_coordinate _ fits, Seen.word_or (Seen.word_range low) (Seen.word_range high), Packing.pack_succ]
  simp only [Int.toNat_natCast]

theorem product_step {M : List Int} {offset x i : Int} (xword : IntTy.u64.InRange x)
    (cell : IntTy.u64.InRange M⟦offset + i⟧) (lo : 0 ≤ i) (hi : i < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .or (productPrefix M offset x i)
      (IntTy.u64.wrap (BitOp.apply .u64 .shl
        (populationParity (IntTy.u64.wrap (BitOp.apply .u64 .and M⟦offset + i⟧ x))) (IntTy.u64.wrap i)))) =
    productPrefix M offset x (i+1) := by
  rw [Seen.word_and cell xword]
  let coord := fun j : Nat => decide (onesIn 64 (M⟦offset + j⟧.toNat &&& x.toNat) % 2 = 1)
  have ik : (i.toNat : Int) = i := Int.toNat_of_nonneg lo
  have bit : populationParity ((M⟦offset + i⟧.toNat &&& x.toNat : Nat) : Int) =
      ((coord i.toNat).toNat : Int) := by
    simp only [populationParity, coord, Int.toNat_natCast, ik]
    generalize onesIn 64 (M⟦offset + i⟧.toNat &&& x.toNat) = count
    change ((count % 2 : Nat) : Int) = _
    rcases Nat.mod_two_eq_zero_or_one count with h | h <;> simp [h]
  rw [bit]
  have h := append_coordinate coord (k := i.toNat) (by lia)
  simpa only [productPrefix, ik, show (i+1).toNat = i.toNat+1 by lia] using h

end Orbmod2.Algorithm
