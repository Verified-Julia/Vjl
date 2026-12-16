import Gen.Inflate
import Vjl.Proof.Logic.Verify
import Vjl.Proof.ContractLibrary
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Ring
import Mathlib.Data.Nat.Bitwise
import Mathlib.Algebra.BigOperators.Group.List.Basic

open Vjl

namespace Inflate

abbrev bits (d : List Int) (p n : Int) : Int := Contract.Library.lsbBits d p n

abbrev bit (d : List Int) (p : Int) : Int := Contract.Library.lsbBits d p 1

theorem bits_eq (d : List Int) (p n : Int) : bits d p n = streamBits d p n.toNat :=
  Contract.Library.readBits_eq_streamBits d p n.toNat

theorem bit_eq (d : List Int) (p : Int) : bit d p = if streamBit d p then 1 else 0 := by
  show bits d p 1 = _
  rw [bits_eq d p 1]
  simp [streamBits]

theorem u64_wrap_of (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) : IntTy.u64.wrap x = x :=
  IntTy.wrap_eq_self (IntTy.inRange_of_lt_width h0 h)

theorem shl_u64 (x c : Int) (h0 : 0 ≤ c) (h : c < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .shl x c) = x * 2 ^ c.toNat % 2 ^ 64 := by
  rw [BitOp.shl_eq_wrap (t := .u64) x ⟨h0, h⟩, IntTy.wrap_unsigned (t := .u64) rfl]
  rfl

theorem or_u64 (a b : Nat) (ha : a < 2 ^ 64) (hb : b < 2 ^ 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .or a b) = ((a ||| b : Nat) : Int) := by
  have hab : a ||| b < 2 ^ 64 := Nat.or_lt_two_pow ha hb
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  rw [Int.emod_eq_of_lt (by lia) (by lia), Int.emod_eq_of_lt (by lia) (by lia), Int.toNat_natCast,
    Int.toNat_natCast]
  exact u64_wrap_of _ (by lia) (by lia)

theorem and63_u8 (c : Int) (h0 : 0 ≤ c) (h : c < 64) :
    IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and c 63)) = c := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, c = n := ⟨c.toNat, by lia⟩
  have hn : n < 64 := by lia
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  interval_cases n <;> rfl

theorem or56_i64 (c : Int) (h0 : 0 ≤ c) (h : c < 64) :
    IntTy.i64.wrap (BitOp.apply .i64 .or c 56) = c % 8 + 56 := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, c = n := ⟨c.toNat, by lia⟩
  have hn : n < 64 := by lia
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  interval_cases n <;> rfl

theorem ashr_i64 (x : Int) (k : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 63) (hk0 : 0 ≤ k) (hk : k < 64) :
    IntTy.i64.wrap (BitOp.apply .i64 .ashr x k) = x / 2 ^ k.toNat :=
  BitOp.ashr_eq (t := .i64) (IntTy.inRange_of_lt_width h0 h) ⟨hk0, hk⟩

theorem or_shl (d : List Int) (P : Int) (w c k : Nat) (hc : c ≤ w) (hw : w ≤ 64) (h64 : c < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .or (streamBits d P w : Int)
      (IntTy.u64.wrap (BitOp.apply .u64 .shl (streamBits d (P + c) k : Int) (c : Int)))) =
      streamBits d P (max w (c + min k (64 - c))) :=
  or_shl_streamBits rfl d P hc hw h64

theorem byte_bits (buf : List Int) (nin i : Int) (hb : ∀ x ∈ buf, IntTy.u8.InRange x) (h0 : 0 ≤ nin)
    (hn : nin ≤ buf.length) (h1 : 1 ≤ i) (h2 : i ≤ nin) :
    buf⟦i⟧ = streamBits (buf.take nin.toNat) (8 * (i - 1)) 8 := by
  have hl : ((buf.take nin.toNat).length : Int) = nin := by
    rw [List.length_take, Nat.min_eq_left (by lia)]; lia
  rw [streamBits_byte _ _ h1 (by lia), idx_take _ _ _ h1 (by lia)]
  have := hb _ (idx_mem h1 (by lia))
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits] at this
  norm_num at this
  rw [Int.emod_eq_of_lt (by lia) (by lia)]
  lia

theorem i64_in {x : Int} (h1 : -4611686018427387904 ≤ x) (h2 : x ≤ 4611686018427387904) : IntTy.i64.InRange x := by
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, if_true]
  norm_num
  constructor <;> lia

theorem u64_of_u8 {x : Int} (h : IntTy.u8.InRange x) : IntTy.u64.InRange x := by
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false] at *
  constructor <;> lia

theorem or_bytes (d : List Int) (P : Int) (m : Nat) (h : m < 8) :
    IntTy.u64.wrap (BitOp.apply .u64 .or (streamBits d P (8 * m) : Int)
      (IntTy.u64.wrap (BitOp.apply .u64 .shl (streamBits d (P + (8 * m : Nat)) 8 : Int) ((8 * m : Nat) : Int)))) =
      streamBits d P (8 * m + 8) := by
  rw [or_shl _ _ _ _ _ le_rfl (by lia) (by lia), Nat.min_eq_left (by lia), Nat.max_eq_right (by lia)]

structure Window (d : List Int) (bb ip cnt : Int) : Prop where
  low : 0 ≤ cnt
  high : cnt < 64
  start : 1 ≤ ip
  width : ∃ w : Nat, cnt ≤ w ∧ w ≤ 64 ∧ bb = streamBits d (8 * (ip - 1) - cnt) w

structure RefillLoop (d : List Int) (bb ip cnt b i c : Int) : Prop where
  window : Window d b i c
  first : cnt ≤ c
  same : 8 * (i - 1) - c = 8 * (ip - 1) - cnt

end Inflate
