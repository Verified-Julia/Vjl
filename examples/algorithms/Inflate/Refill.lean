import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem refill_fast (buf : List Int) (nin bb ip cnt res : Int) (h0 : 0 ≤ nin) (hn : nin ≤ buf.length)
    (hip : ip + 7 ≤ nin) (hres : res = streamBits buf (8 * (ip - 1)) 64) (low : 0 ≤ cnt) (high : cnt < 64)
    (start : 1 ≤ ip)
    (width : ∃ w : Nat, cnt ≤ w ∧ w ≤ 64 ∧ bb = streamBits (buf.take nin.toNat) (8 * (ip - 1) - cnt) w) :
    Window (buf.take nin.toNat)
      (IntTy.u64.wrap (BitOp.apply .u64 .or bb
        (IntTy.u64.wrap (BitOp.apply .u64 .shl res (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and cnt 63)))))))
      (ip + IntTy.i64.wrap (BitOp.apply .i64 .ashr (63 - cnt) 3))
      (IntTy.i64.wrap (BitOp.apply .i64 .or cnt 56)) := by
  obtain ⟨w, hw1, hw2, rfl⟩ := width
  obtain ⟨c, rfl⟩ : ∃ c : Nat, cnt = c := ⟨cnt.toNat, by vjl_lia⟩
  rw [and63_u8 _ low high, ashr_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia), or56_i64 _ low high]
  have hd : res = streamBits (buf.take nin.toNat) (8 * (ip - 1) - c + c) 64 := by
    rw [hres, show 8 * (ip - 1) - (c : Int) + c = 8 * (ip - 1) by ring, streamBits_take _ _ _ _ h0 hn (by vjl_lia)]
  rw [hd, or_shl _ _ _ _ _ (by vjl_lia) hw2 (by vjl_lia), show max w (c + min 64 (64 - c)) = 64 by
    rw [Nat.min_eq_right (by vjl_lia), Nat.max_eq_right (by vjl_lia)]; vjl_lia]
  rw [show (2 : Int) ^ Int.toNat 3 = 8 from rfl]
  refine ⟨?_, ?_, ?_, 64, ?_, le_rfl, ?_⟩
  · vjl_lia
  · vjl_lia
  · vjl_lia
  · vjl_lia
  · rw [show 8 * (ip + (63 - (c : Int)) / 8 - 1) - ((c : Int) % 8 + 56) = 8 * (ip - 1) - c by vjl_lia]

theorem refill_slow (buf : List Int) (nin b i c : Int) (hb : ∀ x ∈ buf, IntTy.u8.InRange x) (h0 : 0 ≤ nin)
    (hn : nin ≤ buf.length) (hc : c < 56) (low : 0 ≤ c) (start : 1 ≤ i)
    (width : ∃ w : Nat, c ≤ w ∧ w ≤ 64 ∧ b = streamBits (buf.take nin.toNat) (8 * (i - 1) - c) w) :
    ∃ w : Nat, c + 8 ≤ w ∧ w ≤ 64 ∧
      (if i ≤ nin then IntTy.u64.wrap (BitOp.apply .u64 .or b
        (IntTy.u64.wrap (BitOp.apply .u64 .shl buf⟦i⟧ (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .and c 63))))))
       else b) = streamBits (buf.take nin.toNat) (8 * (i + 1 - 1) - (c + 8)) w := by
  obtain ⟨w, hw1, hw2, rfl⟩ := width
  obtain ⟨k, rfl⟩ : ∃ k : Nat, c = k := ⟨c.toNat, by vjl_lia⟩
  refine ⟨max w (k + 8), by have := le_max_right w (k + 8); vjl_lia, max_le hw2 (by vjl_lia), ?_⟩
  rw [show 8 * (i + 1 - 1) - ((k : Int) + 8) = 8 * (i - 1) - k by ring]
  split_ifs with hi
  · have hbyte : buf⟦i⟧ = streamBits (buf.take nin.toNat) (8 * (i - 1) - k + k) 8 := by
      rw [byte_bits buf nin i hb h0 hn start hi]
      congr 2
      ring
    rw [and63_u8 _ low (by vjl_lia), hbyte, or_shl _ _ _ _ _ (by vjl_lia) hw2 (by vjl_lia), Nat.min_eq_left (by vjl_lia)]
  · obtain ⟨e, he⟩ := Nat.exists_eq_add_of_le (le_max_left w (k + 8))
    rw [he, streamBits_past]
    have hl : ((buf.take nin.toNat).length : Int) = nin := by
      rw [List.length_take, Nat.min_eq_left (by vjl_lia)]; vjl_lia
    rw [hl]
    vjl_lia


theorem inflate_refill.proof : inflate_refill.Obligations := by
  vjl_auto2
  case «inflate_refill.entry.post(_,_,_).1» => exact refill_fast buf nin bb ip cnt _ (by vjl_lia) (by vjl_lia) (by vjl_lia) inflate_load_post low high start width
  case «inflate_refill.loop1.convert.u64(buf,i)» => exact u64_of_u8 (inRange_idx buf_elems (by vjl_lia) (by vjl_lia))
  case «inflate_refill.loop1.inv.loop1.window.width» =>
    have := refill_slow buf nin b i c buf_elems (by vjl_lia) (by vjl_lia) (by vjl_lia) low start width
    rwa [if_pos (show i ≤ nin by vjl_lia)] at this
  case «inflate_refill.loop1.inv.loop1.2.window.width» =>
    have := refill_slow buf nin b i c buf_elems (by vjl_lia) (by vjl_lia) (by vjl_lia) low start width
    rwa [if_neg (show ¬ i ≤ nin by vjl_lia)] at this

theorem inflate_refill__inbounds.proof : inflate_refill__inbounds.Obligations := by
  vjl_auto2
  case «inflate_refill__inbounds.entry.post(_,_,_).1» => exact refill_fast buf nin bb ip cnt _ (by vjl_lia) (by vjl_lia) (by vjl_lia) inflate_load__inbounds_post low high start width
  case «inflate_refill__inbounds.loop1.convert.u64(buf,i)» => exact u64_of_u8 (inRange_idx buf_elems (by vjl_lia) (by vjl_lia))
  case «inflate_refill__inbounds.loop1.inv.loop1.window.width» =>
    have := refill_slow buf nin b i c buf_elems (by vjl_lia) (by vjl_lia) (by vjl_lia) low start width
    rwa [if_pos (show i ≤ nin by vjl_lia)] at this
  case «inflate_refill__inbounds.loop1.inv.loop1.2.window.width» =>
    have := refill_slow buf nin b i c buf_elems (by vjl_lia) (by vjl_lia) (by vjl_lia) low start width
    rwa [if_neg (show ¬ i ≤ nin by vjl_lia)] at this

end Inflate
