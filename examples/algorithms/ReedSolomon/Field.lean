/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.ReedSolomon
import Vjl.Proof.Bitwise
import Vjl.Proof.Logic.Verify
import ReedSolomon.FieldModel
import Mathlib.Data.List.GetD

open Vjl Vjl.Logic

namespace ReedSolomon

vjl_spec rs_xtime
vjl_spec rs_mul_bits decreasing Int.toNat bits
vjl_spec rs_mul
vjl_spec rs_pow decreasing Int.toNat n
vjl_spec rs_inv

@[simp] theorem toInt_fits (a : GF256) : IntTy.u8.InRange (toInt a) := by
  change 0 ≤ (a.bits.toNat : Int) ∧ (a.bits.toNat : Int) ≤ 255
  exact ⟨Int.natCast_nonneg _, Int.ofNat_le.mpr (Nat.le_of_lt_succ a.bits.isLt)⟩

@[simp] theorem ofInt_toInt (a : GF256) : ofInt (toInt a) = a :=
  GF256.ext (IntTy.word_readWord .u8 a.bits)

theorem toInt_ofInt {a : Int} (ha : IntTy.u8.InRange a) : toInt (ofInt a) = a :=
  IntTy.readWord_word_of_range ha

theorem ofInt_inj {a b : Int} (ha : IntTy.u8.InRange a) (hb : IntTy.u8.InRange b) :
    ofInt a = ofInt b ↔ a = b :=
  ⟨fun h => (toInt_ofInt ha).symm.trans ((congrArg toInt h).trans (toInt_ofInt hb)), congrArg ofInt⟩

def ByteWord (x : List Int) : Prop := ∀ b ∈ x, IntTy.u8.InRange b

theorem byteWord_getD {x : List Int} (typed : ByteWord x) (j : Nat) :
    IntTy.u8.InRange (x.getD j 0) := by
  by_cases hj : j < x.length
  · rw [List.getD_eq_getElem x 0 hj]
    exact typed _ (List.getElem_mem hj)
  · rw [List.getD_eq_default _ _ (by lia)]
    decide

theorem readByte_fits {p : List Int} (hp : ∀ x ∈ p, IntTy.u8.InRange x) (i : Int) :
    IntTy.u8.InRange p⟦i⟧ := byteWord_getD hp _

theorem toInt_eq_zero_iff (a : GF256) : toInt a = 0 ↔ a = 0 := by
  constructor
  · intro h
    simpa only [ofInt_toInt, ofInt_zero] using congrArg ofInt h
  · rintro rfl
    rfl

theorem prefix_write {α β : Type*} (xs : List α) (d v : α) (read : α → β) (f : Nat → β) (k : Nat)
    (bound : k < xs.length) (value : read v = f k)
    (prior : ∀ j < k, read (xs.getD j d) = f j) :
    ∀ j < k+1, read ((xs.set k v).getD j d) = f j := by
  intro j hj
  by_cases eq : j = k
  · subst j
    simpa [List.getD_eq_getElem?_getD, bound] using value
  · simpa only [List.getD_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm eq)] using prior j (by lia)

theorem fieldXor (a b : Int) :
    IntTy.u8.wrap (BitOp.apply .u8 .xor a b) = toInt (ofInt a + ofInt b) :=
  BitOp.xor_word .u8 a b

private abbrev byteRead (w : BitVec 8) := IntTy.u8.readWord w

private theorem byteRead_eq_one (w : BitVec 8) : byteRead w = 1 ↔ w = 1 :=
  ⟨fun h => (IntTy.word_readWord .u8 w).symm.trans (congrArg IntTy.u8.word h), fun h => h ▸ rfl⟩

private theorem xtime_bytes (a : BitVec 8) :
    Specs.rs_field_xtime (byteRead a) = byteRead (xtime a) := by
  have cmp : (byteRead a ≥ 128) ↔ 128 ≤ a := by
    change (128 : Int) ≤ (a.toNat : Int) ↔ 128 ≤ a.toNat
    exact Int.ofNat_le
  simp only [Specs.rs_field_xtime, xtime, BitOp.shl_word .u8 _ 1 (by decide),
    BitOp.xor_word, IntTy.word_readWord, cmp]
  split <;> rfl

private theorem mulBits_bytes (a b : BitVec 8) (n : Nat) :
    Specs.rs_field_mul_bits (byteRead a) (byteRead b) n =
      byteRead (mulBits n a b) := by
  induction n generalizing a b with
  | zero =>
    rw [Specs.rs_field_mul_bits, if_pos (by decide)]
    rfl
  | succ n ih =>
    rw [Specs.rs_field_mul_bits, if_neg (by lia)]
    simp only [Nat.cast_succ, Int.add_sub_cancel, BitOp.lshr_word .u8 _ 1 (by decide),
      xtime_bytes, IntTy.word_readWord, BitOp.and_word, mulBits]
    change (if byteRead (b &&& 1) = 1 then
      IntTy.u8.wrap (BitOp.apply .u8 .xor (byteRead a)
        (Specs.rs_field_mul_bits (byteRead (xtime a)) (byteRead (b >>> 1)) n))
      else Specs.rs_field_mul_bits (byteRead (xtime a)) (byteRead (b >>> 1)) n) =
      byteRead (if b &&& 1 = 1 then a ^^^ mulBits n (xtime a) (b >>> 1) else mulBits n (xtime a) (b >>> 1))
    simp only [byteRead_eq_one, ih]
    split <;> simp only [BitOp.xor_word, IntTy.word_readWord]

theorem fieldMul {a b : Int} (ha : IntTy.u8.InRange a) (hb : IntTy.u8.InRange b) :
    Specs.rs_field_mul a b = toInt (ofInt a * ofInt b) := by
  rw [Specs.rs_field_mul]
  change Specs.rs_field_mul_bits a b 8 =
    IntTy.u8.readWord (mulBits 8 (IntTy.u8.word a) (IntTy.u8.word b))
  have eq := mulBits_bytes (IntTy.u8.word a) (IntTy.u8.word b) 8
  rw [show ((8 : Nat) : Int) = 8 by decide] at eq
  simpa only [byteRead, IntTy.readWord_word_of_range ha, IntTy.readWord_word_of_range hb] using eq

theorem fieldPow {a : Int} (ha : IntTy.u8.InRange a) (n : Int) :
    Specs.rs_field_pow a n = toInt (ofInt a ^ n.toNat) := by
  rw [Specs.rs_field_pow]
  split
  · have hn : n.toNat = 0 := by lia
    rw [hn, pow_zero]
    rfl
  · have ih := fieldPow ha (n-1)
    rw [ih, fieldMul (toInt_fits _) ha, ofInt_toInt]
    have hn : n.toNat = (n-1).toNat + 1 := by lia
    rw [hn, pow_succ]
termination_by n.toNat
decreasing_by lia

theorem fieldPow_square {a n : Int} (ha : IntTy.u8.InRange a) (hn : 0 ≤ n) :
    let half := Specs.rs_field_pow a (n.tdiv 2)
    let square := Specs.rs_field_mul half half
    Specs.rs_field_pow a n =
      if n.tmod 2 = 0 then square else Specs.rs_field_mul square a := by
  dsimp only
  rw [Int.tdiv_eq_ediv_of_nonneg hn, Int.tmod_eq_emod_of_nonneg hn, fieldPow ha, fieldPow ha,
    fieldMul (toInt_fits _) (toInt_fits _), ofInt_toInt, fieldMul (toInt_fits _) ha, ofInt_toInt]
  split <;> rename_i low
  · have hn' : n.toNat = (n / 2).toNat + (n / 2).toNat := by lia
    rw [hn', pow_add]
  · have hn' : n.toNat = ((n / 2).toNat + (n / 2).toNat) + 1 := by lia
    rw [hn', pow_succ, pow_add]

macro "rs_field_close" : tactic => `(tactic|
  first
  | (unfold Obl; rw [Specs.rs_field_xtime]; split <;> first | rfl | contradiction)
  | (unfold Obl; subst_vars; conv_rhs => rw [Specs.rs_field_mul_bits]
     split <;> first | rfl | (exfalso; lia) | (split <;> first | rfl | contradiction))
  | (unfold Obl Specs.rs_field_mul; assumption)
  | (unfold Obl; subst_vars; rw [fieldPow (by assumption)]; rfl)
  | (unfold Obl; subst_vars; conv_rhs => rw [fieldPow_square (by assumption) (by assumption)]
     split <;> first | rfl | contradiction))

end ReedSolomon
