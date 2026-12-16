/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Verify
import Vjl.Proof.BitStream
open Vjl Vjl.Logic

namespace BitStreamLaws

example (d : List Int) (p : Int) (n i : Nat) :
    (streamBits d p n).testBit i = (decide (i < n) && streamBit d (p + i)) := testBit_streamBits d p n i

example (d : List Int) (p : Int) (n : Nat) (h : n ≤ 64) : streamBits d p n < 2 ^ 64 := streamBits_lt_of_le h

example (d : List Int) (p : Int) (n k : Nat) (h : k ≤ n) :
    streamBits d p n % 2 ^ k = streamBits d p k ∧ streamBits d p n / 2 ^ k = streamBits d (p + k) (n - k) :=
  ⟨streamBits_mod d p n k h, streamBits_div d p n k h⟩

example (buf : List Int) (hb : ∀ x ∈ buf, IntTy.u8.InRange x) (i : Int) (h1 : 1 ≤ i) (h2 : i + 1 ≤ buf.length) :
    ((streamBits buf (8 * (i - 1)) 16 : Nat) : Int) = buf⟦i⟧ + 256 * buf⟦i + 1⟧ := by
  rw [show (16 : Nat) = 8 + 8 from rfl, streamBits_add, idx_eq_streamBits hb h1 (by lia),
    idx_eq_streamBits hb (k := i + 1) (by lia) h2, show 8 * (i - 1) + ((8 : Nat) : Int) = 8 * (i + 1 - 1) by lia]
  lia

example (buf : List Int) (nin p : Int) (n : Nat) (h0 : 0 ≤ nin) (h1 : nin ≤ buf.length) (h : p + n ≤ 8 * nin) :
    streamBits (buf.take nin.toNat) p n = streamBits buf p n :=
  streamBits_take buf nin p n h0 h1 h

example (d : List Int) (P : Int) (w c k : Nat) (hc : c ≤ w) (hw : w ≤ 64) (h64 : c < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .or (streamBits d P w : Int)
      (IntTy.u64.wrap (BitOp.apply .u64 .shl (streamBits d (P + c) k : Int) (c : Int)))) =
      streamBits d P (max w (c + min k (64 - c))) :=
  or_shl_streamBits rfl d P hc hw h64

example (d : List Int) (P : Int) (m : Nat) (h : m < 8) :
    IntTy.u64.wrap (BitOp.apply .u64 .or (streamBits d P (8 * m) : Int)
      (IntTy.u64.wrap (BitOp.apply .u64 .shl (streamBits d (P + (8 * m : Nat)) 8 : Int) ((8 * m : Nat) : Int)))) =
      streamBits d P (8 * m + 8) := by
  rw [or_shl_streamBits rfl d P (Nat.le_refl _) (by change 8 * m ≤ 64; lia) (by change 8 * m < 64; lia)]
  congr 1
  lia

example (d : List Int) (p : Int) (a b : Nat) (h : 8 * (d.length : Int) ≤ p + a) :
    streamBits d p (a + b) = streamBits d p a := streamBits_past d p a b h

end BitStreamLaws
