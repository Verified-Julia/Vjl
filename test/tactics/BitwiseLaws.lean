/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace BitwiseLaws

example (x : Int) (h0 : 0 ≤ x) (h : x < 256) : IntTy.u8.wrap x = x := IntTy.wrap_eq_self (by lia)

example (x : Int) (h0 : -2 ^ 63 ≤ x) (h : x < 2 ^ 63) : IntTy.i64.wrap x = x := IntTy.wrap_eq_self (by lia)

example (x c : Int) (h0 : 0 ≤ c) (h : c < 64) (hx : 0 ≤ x) (hb : x * 2 ^ c.toNat < 2 ^ 62) :
    IntTy.i64.wrap (BitOp.apply .i64 .shl x c) = x * 2 ^ c.toNat :=
  BitOp.shl_eq (by lia) (by have := Int.mul_nonneg hx (Int.le_of_lt (two_pow_pos c.toNat)); lia)

example (x : Int) (h0 : 0 ≤ x) (h : x ≤ 15) :
    IntTy.i64.wrap (BitOp.apply .i64 .shl 1 (IntTy.u8.wrap x)) = 2 ^ x.toNat := by
  rw [IntTy.wrap_eq_self (show IntTy.u8.InRange x by lia), BitOp.shl_one h0 (by lia)]

example (x : Int) (h0 : 0 ≤ x) (h : x < 63) : IntTy.u64.wrap (BitOp.apply .u64 .shl 1 x) = 2 ^ x.toNat :=
  BitOp.shl_one h0 (by lia)

example {e : Int} (lo : 0 ≤ e) (hi : e ≤ 63) :
    IntTy.u128.wrap (BitOp.apply .u128 .shl 1 (IntTy.u64.wrap e)) = (2 : Int) ^ e.toNat := by
  rw [IntTy.wrap_eq_self (show IntTy.u64.InRange e by lia), BitOp.shl_one lo (by lia)]

example (x k : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 63) (hk0 : 0 ≤ k) (hk : k < 64) :
    IntTy.i64.wrap (BitOp.apply .i64 .ashr x k) = x / 2 ^ k.toNat :=
  BitOp.ashr_eq (by lia) (by lia)

example (x : Int) (h : IntTy.i64.InRange x) : IntTy.i64.wrap (BitOp.apply .i64 .ashr x (IntTy.u64.wrap 1)) = x / 2 := by
  rw [show IntTy.u64.wrap 1 = 1 by decide, BitOp.ashr_eq h (by decide)]
  rfl

example (x k : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) (hk0 : 0 ≤ k) (hk : k < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .lshr x k) = x / 2 ^ k.toNat :=
  BitOp.lshr_eq h0 (by lia) (by lia)

example {x : Int} (hx : IntTy.u64.InRange x) :
    IntTy.u64.wrap (BitOp.apply .u64 .lshr x (IntTy.u64.wrap 6)) = x / 64 := by
  rw [show IntTy.u64.wrap 6 = 6 by decide, BitOp.lshr_eq hx.1 hx.2 (by decide)]
  rfl

example (x : Int) (k : Nat) (hk : k ≤ 64) : IntTy.u64.wrap (BitOp.apply .u64 .and x (2 ^ k - 1)) = x % 2 ^ k :=
  BitOp.and_two_pow_sub_one x (by lia)

example (x : Int) (k : Nat) (hk : k ≤ 62) (m : Int) (hm : m = 2 ^ k - 1) :
    IntTy.i64.wrap (BitOp.apply .i64 .and x m) = x % 2 ^ k :=
  BitOp.and_mask x hm (by lia)

example (n : Nat) (k : Nat) (hk : k ≤ 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .and (n : Int) (IntTy.u64.wrap (2 ^ k - 1))) = (n : Int) % 2 ^ k := by
  rw [IntTy.wrap_eq_self (IntTy.inRange_two_pow_sub_one (by lia)), BitOp.and_two_pow_sub_one _ (by lia)]

example (y : Int) : IntTy.u64.wrap (BitOp.apply .u64 .and (IntTy.u64.wrap y) 2047) = IntTy.u64.wrap y % 2048 := by
  rw [BitOp.and_mask _ (k := 11) (by decide) (by lia)]
  rfl

example (i : Int) : IntTy.i64.wrap (BitOp.apply .i64 .and i 1) = i % 2 := BitOp.and_one .i64 i

example (e : Int) (h0 : 0 ≤ e) (h : e < 2 ^ 32) :
    IntTy.u32.wrap (BitOp.apply .u32 .lshr e 8) = e / 256 ∧
    IntTy.u32.wrap (BitOp.apply .u32 .and e 31) = e % 32 ∧
    IntTy.u32.wrap (BitOp.apply .u32 .and (e / 256) 255) = e / 256 % 256 ∧
    IntTy.u8.wrap (IntTy.u32.wrap (BitOp.apply .u32 .lshr e 16)) = e / 65536 % 256 := by
  have q := ediv_two_pow_bounds h0 8
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [BitOp.lshr_eq h0 (by lia) (by decide)]
    rfl
  · rw [BitOp.and_mask e (k := 5) (by decide) (by lia)]
    rfl
  · rw [BitOp.and_mask _ (k := 8) (by decide) (by lia)]
    rfl
  · rw [BitOp.lshr_eq h0 (by lia) (by decide), IntTy.wrap_unsigned rfl]
    rfl

example (x y : Int) (k : Nat) (hx : 0 ≤ x) (hxk : x % 2 ^ k = 0) (hy : 0 ≤ y) (hyk : y < 2 ^ k)
    (hb : x + y < 2 ^ 62) : IntTy.i64.wrap (BitOp.apply .i64 .or x y) = x + y :=
  BitOp.or_eq_add hx hxk hy hyk (by lia)

example (s l : Int) (h0 : 0 ≤ s) (h1 : s < 320) (hl : 1 ≤ l) (hl' : l ≤ 15) :
    IntTy.i64.wrap (BitOp.apply .i64 .or (IntTy.i64.wrap (BitOp.apply .i64 .shl s 16)) l) = s * 65536 + l := by
  rw [BitOp.shl_eq (by decide) (by lia), show (2 : Int) ^ (16 : Int).toNat = 65536 by rfl,
    BitOp.or_eq_add (k := 16) (by lia) (by lia) (by lia) (by lia) (by lia)]

example (x y : Int) (hx0 : 0 ≤ x) (hx : x < 256) (hy0 : 0 ≤ y) (hy : y < 256) :
    IntTy.i64.wrap (BitOp.apply .i64 .or (y * 256) x) = x + 256 * y := by
  rw [BitOp.or_eq_add (k := 8) (by lia) (by lia) hx0 (by lia) (by lia)]
  lia

example {a b : Int} (ha : IntTy.u64.InRange a) (hb : IntTy.u64.InRange b) :
    IntTy.u64.wrap (BitOp.apply .u64 .and a b) = ((a.toNat &&& b.toNat : Nat) : Int) ∧
    IntTy.u64.wrap (BitOp.apply .u64 .or a b) = ((a.toNat ||| b.toNat : Nat) : Int) ∧
    IntTy.u64.wrap (BitOp.apply .u64 .xor a b) = ((a.toNat ^^^ b.toNat : Nat) : Int) :=
  ⟨BitOp.and_nat ha.1 ha.2 hb.1 hb.2, BitOp.or_nat ha.1 ha.2 hb.1 hb.2, BitOp.xor_nat ha.1 ha.2 hb.1 hb.2⟩

example {w : Int} (h : IntTy.u64.InRange w) : unsignedOf .u64 w = w.toNat := IntTy.unsignedOf_of_le_max h.1 h.2

example (l : Int) (h : l ≤ 11) : (2 : Int) ^ l.toNat ≤ 2 ^ 11 ∧ (1 : Int) ≤ 2 ^ l.toNat :=
  ⟨two_pow_toNat_le (by lia), one_le_two_pow _⟩

example (k : Nat) (hk : k ≤ 64) : (2 : Int) ^ k ≤ 2 ^ 64 := two_pow_le_two_pow hk

example (l : Int) (h0 : 0 ≤ l) : (2 : Int) ^ (l + 1).toNat = 2 * 2 ^ l.toNat := two_pow_toNat_succ h0

example (x : Int) (k : Nat) : 0 ≤ x % 2 ^ k ∧ x % 2 ^ k < 2 ^ k := emod_two_pow_bounds x k

example (k : Nat) (h : k < 63) : IntTy.i64.InRange (2 ^ k) := IntTy.inRange_two_pow (by lia)

example (t : IntTy) : t.max = 2 ^ t.width - 1 := IntTy.max_eq_width t

example (k : Nat) (h : k ≤ 63) : (k : Int) ≤ IntTy.i64.width := by lia

example {w : Int} (h : IntTy.u64.InRange w) : IntTy.u64.wrap (BitFn.apply .u64 .not w) = 2 ^ 64 - 1 - w := by
  rw [BitFn.not_unsigned rfl h.1 h.2]
  rfl

example {x : Int} (h : IntTy.i32.InRange x) : IntTy.i32.wrap (BitFn.apply .i32 .not x) = -x - 1 :=
  BitFn.not_signed rfl h

end BitwiseLaws
