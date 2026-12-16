/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.Algebra.Field.MinimalAxioms
import Mathlib.Data.List.Iterate
import Mathlib.Data.List.Sort
import Mathlib.Data.FinEnum
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Basic
import Mathlib.Algebra.GroupWithZero.Units.Fintype
import Mathlib.Algebra.CharP.Basic
import Mathlib.Tactic

set_option maxRecDepth 10000

namespace ReedSolomon

open Function

@[ext] structure GF256 where
  bits : BitVec 8
  deriving DecidableEq

def ofByte : BitVec 8 → GF256 := GF256.mk

def ofInt (a : Int) : GF256 := ofByte (BitVec.ofInt 8 a)

def toInt (a : GF256) : Int := a.bits.toNat

def xtime (a : BitVec 8) : BitVec 8 :=
  if 128 ≤ a then (a <<< 1) ^^^ 29 else a <<< 1

def mulBits : Nat → BitVec 8 → BitVec 8 → BitVec 8
  | 0, _, _ => 0
  | n + 1, a, b =>
    let tail := mulBits n (xtime a) (b >>> 1)
    if b &&& 1 = 1 then a ^^^ tail else tail

private theorem xtime_zero : xtime 0 = 0 := rfl

private theorem xtime_xor (a b : BitVec 8) :
    xtime (a ^^^ b) = xtime a ^^^ xtime b := by
  have top (w : BitVec 8) : 128 ≤ w ↔ w.msb = true :=
    BitVec.intMin_le_iff_msb_eq_true (by decide)
  simp only [xtime, top, BitVec.msb_xor, BitVec.shiftLeft_xor_distrib]
  have swap (x y z : BitVec 8) : x ^^^ (y ^^^ z) = y ^^^ (x ^^^ z) := by
    rw [← BitVec.xor_assoc, BitVec.xor_comm x y, BitVec.xor_assoc]
  cases a.msb <;> cases b.msb <;> simp [BitVec.xor_assoc, BitVec.xor_comm, swap]

private theorem mulBits_xtime (n : Nat) (a b : BitVec 8) :
    mulBits n (xtime a) b = xtime (mulBits n a b) := by
  induction n generalizing a b with
  | zero => rfl
  | succ n ih =>
    simp only [mulBits]
    split <;> simp only [xtime_xor, ih]

private theorem mulBits_zero_left (n : Nat) (a : BitVec 8) :
    mulBits n 0 a = 0 := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    simp only [mulBits, xtime_zero, ih]
    split <;> rfl

private theorem mulBits_one (a : BitVec 8) : mulBits 8 1 a = a := by
  have allBytes : ∀ b : Fin 256, mulBits 8 1 (BitVec.ofFin b) = BitVec.ofFin b := by decide +kernel
  exact allBytes a.toFin

private theorem period_covers (a : BitVec 8) (ha : a ≠ 0) :
    ∃ i < 255, a = xtime^[i] 1 := by
  let orbit := List.iterate xtime 1 255
  have coverage : (orbit.map BitVec.toNat).insertionSort (· ≤ ·) = List.range' 1 255 := by decide +kernel
  have ha' : 0 < a.toNat := by
    apply Nat.pos_of_ne_zero
    intro hz
    exact ha (BitVec.eq_of_toNat_eq hz)
  have bound : a.toNat < 256 := a.isLt
  have hm : a.toNat ∈ List.range' 1 255 := by
    rw [List.mem_range'_1]
    exact ⟨ha', bound⟩
  rw [← coverage, (List.perm_insertionSort _ _).mem_iff] at hm
  obtain ⟨b, hb, heq⟩ := List.mem_map.mp hm
  exact List.mem_iterate.mp ((BitVec.eq_of_toNat_eq heq) ▸ hb)

private theorem byte_cases (a : BitVec 8) : a = 0 ∨ ∃ i : ℕ, a = xtime^[i] 1 := by
  by_cases zero : a = 0
  · exact Or.inl zero
  · obtain ⟨i, _, hi⟩ := period_covers a zero
    exact Or.inr ⟨i, hi⟩

private theorem mulBits_orbit (i : Nat) (a b : BitVec 8) :
    mulBits 8 (xtime^[i] a) b = xtime^[i] (mulBits 8 a b) := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Function.iterate_succ_apply', Function.iterate_succ_apply', mulBits_xtime, ih]

private theorem orbit_xor (i : Nat) (a b : BitVec 8) :
    xtime^[i] (a ^^^ b) = xtime^[i] a ^^^ xtime^[i] b := by
  induction i with
  | zero => rfl
  | succ i ih => simp only [Function.iterate_succ_apply', ih, xtime_xor]

private theorem orbit_zero (i : Nat) : xtime^[i] 0 = 0 := Function.iterate_fixed xtime_zero i

instance : Zero GF256 := ⟨⟨0⟩⟩
instance : One GF256 := ⟨⟨1⟩⟩
instance : Add GF256 := ⟨fun a b => ⟨a.bits ^^^ b.bits⟩⟩
instance : Neg GF256 := ⟨id⟩
instance : Mul GF256 := ⟨fun a b => ⟨mulBits 8 a.bits b.bits⟩⟩

private theorem gf_add_assoc (a b c : GF256) : a + b + c = a + (b + c) :=
  GF256.ext (BitVec.xor_assoc _ _ _)

private theorem gf_zero_add (a : GF256) : 0 + a = a := GF256.ext BitVec.zero_xor

private theorem gf_neg_add (a : GF256) : -a + a = 0 := GF256.ext BitVec.xor_self

private theorem gf_one_mul (a : GF256) : 1 * a = a := GF256.ext (mulBits_one _)

private theorem gf_assoc (a b c : GF256) : a * b * c = a * (b * c) := by
  apply GF256.ext
  change mulBits 8 (mulBits 8 a.bits b.bits) c.bits = mulBits 8 a.bits (mulBits 8 b.bits c.bits)
  rcases byte_cases a.bits with h | ⟨i, h⟩ <;>
    simp only [h, mulBits_zero_left, mulBits_orbit, mulBits_one]

private theorem gf_comm (a b : GF256) : a * b = b * a := by
  apply GF256.ext
  change mulBits 8 a.bits b.bits = mulBits 8 b.bits a.bits
  rcases byte_cases a.bits with ha | ⟨i, ha⟩ <;> rcases byte_cases b.bits with hb | ⟨j, hb⟩ <;>
    simp only [ha, hb, mulBits_zero_left, mulBits_orbit, mulBits_one, orbit_zero,
      ← Function.iterate_add_apply, Nat.add_comm]

private theorem gf_distrib (a b c : GF256) : a * (b + c) = a * b + a * c := by
  apply GF256.ext
  change mulBits 8 a.bits (b.bits ^^^ c.bits) = mulBits 8 a.bits b.bits ^^^ mulBits 8 a.bits c.bits
  rcases byte_cases a.bits with h | ⟨i, h⟩ <;>
    simp only [h, mulBits_zero_left, mulBits_orbit, mulBits_one, orbit_xor]
  rfl

private abbrev gfRing : CommRing GF256 := CommRing.ofMinimalAxioms
  gf_add_assoc gf_zero_add gf_neg_add gf_assoc gf_comm gf_one_mul gf_distrib

def alpha : GF256 := ⟨2⟩

private theorem mulBits_two (a : BitVec 8) : mulBits 8 2 a = xtime a := by
  change mulBits 8 (xtime 1) a = _
  rw [mulBits_xtime, mulBits_one]

section
local instance : CommRing GF256 := gfRing

private theorem orbit_as_power (n : Nat) : (alpha ^ n).bits = xtime^[n] 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Function.iterate_succ_apply']
    change mulBits 8 2 (alpha ^ n).bits = _
    rw [mulBits_two, ih]

private theorem alpha_period : alpha ^ 255 = 1 := by
  apply GF256.ext
  rw [orbit_as_power]
  change xtime^[255] 1 = (1 : BitVec 8)
  decide

private theorem pow_period {a : GF256} (ha : a ≠ 0) : a ^ 255 = 1 := by
  have hbits : a.bits ≠ 0 := fun h => ha (GF256.ext h)
  obtain ⟨n, _, hn⟩ := period_covers _ hbits
  have heq : a = alpha ^ n := GF256.ext (hn.trans (orbit_as_power n).symm)
  rw [heq, ← pow_mul, Nat.mul_comm, pow_mul, alpha_period, one_pow]

instance : Inv GF256 := ⟨fun a => a ^ 254⟩

private theorem gf_mul_inv (a : GF256) (ha : a ≠ 0) : a * a⁻¹ = 1 := by
  change a * a ^ 254 = 1
  rw [← pow_succ', pow_period ha]

private theorem gf_inv_zero : (0 : GF256)⁻¹ = 0 := zero_pow (by decide : 254 ≠ 0)
end

instance : Field GF256 := Field.ofMinimalAxioms GF256
  gf_add_assoc gf_zero_add gf_neg_add gf_assoc gf_comm gf_one_mul gf_mul_inv gf_inv_zero
  gf_distrib ⟨0, 1, by decide⟩

instance : CharP GF256 2 := (CharP.charP_iff_prime_eq_zero (R := GF256) Nat.prime_two).mpr (by decide)

private def byteIndex : GF256 ≃ Fin 256 :=
  ⟨fun a => a.bits.toFin, fun i => ⟨BitVec.ofFin i⟩, fun _ => rfl, fun _ => rfl⟩

instance : Fintype GF256 := Fintype.ofEquiv _ byteIndex.symm

theorem card_GF256 : Fintype.card GF256 = 256 :=
  (Fintype.card_congr byteIndex).trans (Fintype.card_fin 256)

theorem alpha_ne_zero : alpha ≠ 0 := by decide

theorem alpha_defining_polynomial : alpha ^ 8 + alpha ^ 4 + alpha ^ 3 + alpha ^ 2 + 1 = 0 := by
  decide

theorem orderOf_alpha : orderOf alpha = 255 := by
  let g := Units.mk0 alpha alpha_ne_zero
  have generates (x : GF256ˣ) : x ∈ Submonoid.powers g := by
    obtain ⟨i, _, hi⟩ := period_covers (x : GF256).bits (fun h => x.ne_zero (GF256.ext h))
    exact ⟨i, Units.ext (GF256.ext ((orbit_as_power i).trans hi.symm))⟩
  calc orderOf alpha = orderOf g := orderOf_units (y := g)
       _ = Nat.card GF256ˣ := orderOf_eq_card_of_forall_mem_powers generates
       _ = 255 := by rw [Nat.card_units, Nat.card_eq_fintype_card, card_GF256]

theorem alpha_pow_injective {i j : Nat} (hi : i < 255) (hj : j < 255)
    (heq : alpha ^ i = alpha ^ j) : i = j :=
  pow_injOn_Iio_orderOf (x := alpha) (by rwa [Set.mem_Iio, orderOf_alpha])
    (by rwa [Set.mem_Iio, orderOf_alpha]) heq

@[simp] theorem ofInt_zero : ofInt 0 = 0 := rfl
@[simp] theorem ofInt_one : ofInt 1 = 1 := rfl
@[simp] theorem ofInt_two : ofInt 2 = alpha := rfl

theorem gf_inv_eq_pow (a : GF256) : a⁻¹ = a ^ 254 := rfl

@[simp] theorem gf_neg (a : GF256) : -a = a := rfl

end ReedSolomon
