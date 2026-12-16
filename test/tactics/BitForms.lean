/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Logic.Stage
open Vjl Vjl.Logic

namespace BitFormsTest

def Hidden (p : Prop) : Prop := p

example (tb len : Int) (h1 : 1 ≤ tb) (h2 : tb ≤ 11) (pre : len = 2 ^ tb.toNat) :
    Obl .inv "inv.len" (len = IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.shl 1 (IntTy.u8.wrap tb))) := by
  vjl_close2

example (tb : Int) (h1 : 1 ≤ tb) (h2 : tb ≤ 11) :
    Obl .inv "inv.high" (0 ≤ IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.shl 1 (IntTy.u8.wrap tb))) := by
  vjl_close2

example (code l : Int) (h1 : 1 ≤ l) (h2 : l ≤ 15)
    (fits : code < IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.shl 1 (IntTy.u8.wrap l))) :
    Obl .inv "inv.code_fits" (code < 2 ^ l.toNat) := by
  vjl_close2

example (i x : Int) (hx : 0 ≤ x) (hx2 : x < 32) (i_range : IntTy.i64.InRange i) :
    Obl .post "post"
      (IntTy.i64.wrap (BitOp.apply .i64 .and (IntTy.i64.wrap (BitOp.apply .i64 .ashr i (IntTy.u8.wrap x))) 255) =
        i / 2 ^ x.toNat % 256) := by
  vjl_close2

example (i x mask : Int) (hx : 0 ≤ x) (hx2 : x < 32) (hm : mask = 2 ^ x.toNat - 1) :
    Obl .post "post" (IntTy.i64.wrap (BitOp.apply .i64 .and i mask) = i % 2 ^ x.toNat) := by
  vjl_close2

example (e : Int) (e_range : IntTy.u32.InRange e) :
    Obl .post "post" (IntTy.u32.wrap (BitOp.apply .u32 .and (IntTy.u32.wrap (BitOp.apply .u32 .lshr e 8)) 255) =
      e / 256 % 256) := by
  vjl_close2

example (e : Int) : Obl .post "post" (IntTy.u32.wrap (BitOp.apply .u32 .and 31 e) = e % 32) := by
  vjl_close2

example (b c : Int) (b_range : IntTy.u64.InRange b) (h0 : 0 ≤ c) (h1 : c < 64) :
    Obl .post "post"
      (IntTy.u64.wrap (BitOp.apply .u64 .lshr b (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and c 63)))) =
        b / 2 ^ c.toNat) := by
  vjl_close2

example (x : Int) (x_range : IntTy.u64.InRange x) (small : x < 1000) :
    Obl .post "post" (IntTy.u64.wrap (BitOp.apply .u64 .shl x 8) = x * 256) := by
  vjl_close2

example (i : Int) (ee : List Int) (len : (ee.length : Int) = 256) :
    Obl .bounds "bounds"
      (1 ≤ IntTy.i64.wrap (BitOp.apply .i64 .and (IntTy.i64.wrap (BitOp.apply .i64 .ashr i 3)) 255) + 1 ∧
        IntTy.i64.wrap (BitOp.apply .i64 .and (IntTy.i64.wrap (BitOp.apply .i64 .ashr i 3)) 255) + 1 ≤ ee.length) := by
  vjl_close2

example (x : Int) (lo : 0 ≤ x) (hi : x < 200) : Obl .convert "convert" (IntTy.u8.wrap (x + 1) = x + 1) := by
  vjl_close2

example (s l : Int) (hs : 0 ≤ s) (hs2 : s < 320) (hl : 0 ≤ l) (hl2 : l ≤ 15) :
    Obl .post "post" (IntTy.i64.wrap (BitOp.apply .i64 .or (IntTy.i64.wrap (BitOp.apply .i64 .shl s 16)) l) =
      s * 65536 + l) := by
  vjl_close2

example (l : Int) (hl : 0 ≤ l) (hl2 : l ≤ 15) :
    Obl .convert "convert" (IntTy.u32.InRange (IntTy.i64.wrap (BitOp.apply .i64 .or 512 l))) := by
  vjl_close2

example (cnt : Int) (lo : 0 ≤ cnt) (hi : cnt < 64) :
    Obl .post "post.2" (56 ≤ IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.or cnt 56)) := by
  vjl_close2

example (ip cnt : Int) (lo : 0 ≤ cnt) (hi : cnt < 64) :
    Obl .post "post.3" (8 * (ip + IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.ashr (63 - cnt) 3) - 1) -
      IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.or cnt 56) = 8 * (ip - 1) - cnt) := by
  vjl_close2

/--
trace: x : Int
hh : Hidden (IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.shl x 8) = x * 256)
⊢ Obl Kind.post "post" (IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.shl x 8) = x * 256)
-/
#guard_msgs in
example (x : Int) (hh : Hidden (IntTy.u64.wrap (BitOp.apply .u64 .shl x 8) = x * 256)) :
    Obl .post "post" (IntTy.u64.wrap (BitOp.apply .u64 .shl x 8) = x * 256) := by
  vjl_close2
  trace_state
  exact hh

/--
trace: tb len : Int
h1 : 1 ≤ tb
h2 : tb ≤ 11
pre : len = 2 ^ tb.toNat
⊢ len = 2 ^ tb.toNat
-/
#guard_msgs in
example (tb len : Int) (h1 : 1 ≤ tb) (h2 : tb ≤ 11) (pre : len = 2 ^ tb.toNat) :
    len = IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.shl 1 (IntTy.u8.wrap tb)) := by
  vjl_bits
  trace_state
  exact pre

/--
trace: code l : Int
h1 : 1 ≤ l
h2 : l ≤ 15
fits : code < 2 ^ l.toNat
⊢ code < 2 ^ l.toNat
-/
#guard_msgs in
example (code l : Int) (h1 : 1 ≤ l) (h2 : l ≤ 15)
    (fits : code < IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.shl 1 (IntTy.u8.wrap l))) : code < 2 ^ l.toNat := by
  vjl_bits
  trace_state
  exact fits

/--
trace: n : Int
hh : Hidden (IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.ashr n 3) = n / 8)
⊢ IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.ashr n 3) = n / 8
-/
#guard_msgs in
example (n : Int) (hh : Hidden (IntTy.i64.wrap (BitOp.apply .i64 .ashr n 3) = n / 8)) :
    IntTy.i64.wrap (BitOp.apply .i64 .ashr n 3) = n / 8 := by
  fail_if_success vjl_bits
  trace_state
  exact hh

end BitFormsTest
