import Inflate.Main

open Vjl

namespace Inflate

theorem align_eq (q : Int) : salign q = 8 * ((q + 7) / 8) := by
  unfold salign
  rw [Specs.inflate_align, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]

theorem sstoredAt_eq (d : List Int) (q : Int) : sstoredAt d (q - 3) = sstored d (q - 3) (salign q) := by
  rw [sstoredAt, show q - 3 + 3 = q by ring]

theorem byte_eq (d : List Int) (i : Int) (h1 : 1 ≤ i) (h2 : i ≤ d.length) : sbyte d i = d⟦i⟧ := by
  unfold sbyte
  rw [Specs.inflate_byte, if_pos ⟨h1, h2⟩, add_zero]

theorem bits16 (buf : List Int) (nin i : Int) (hb : ∀ x ∈ buf, IntTy.u8.InRange x) (h0 : 0 ≤ nin)
    (hn : nin ≤ buf.length) (h1 : 1 ≤ i) (h2 : i + 1 ≤ nin) :
    bits (buf.take nin.toNat) (8 * (i - 1)) 16 = buf⟦i⟧ + 256 * buf⟦i + 1⟧ := by
  rw [bits_eq, show (16 : Int).toNat = 8 + 8 from rfl, streamBits_add, byte_bits buf nin i hb h0 hn h1 (by lia),
    byte_bits buf nin (i + 1) hb h0 hn (by lia) h2, show 8 * (i - 1) + ((8 : Nat) : Int) = 8 * (i + 1 - 1) by push_cast; ring]
  push_cast
  rfl

theorem byte_pair (x y : Int) (hx0 : 0 ≤ x) (hx : x < 256) (hy0 : 0 ≤ y) (hy : y < 256) :
    IntTy.i64.wrap (BitOp.apply .i64 .or x (IntTy.i64.wrap (BitOp.apply .i64 .shl y 8))) = x + 256 * y := by
  rw [shl_i64 _ _ (by lia) (by lia) hy0 (by norm_num; lia), show (2 : Int) ^ (8 : Int).toNat = 256 from rfl,
    show x + 256 * y = y * 256 + x by ring]
  rw [show IntTy.i64.wrap (BitOp.apply .i64 .or x (y * 256)) = IntTy.i64.wrap (BitOp.apply .i64 .or (y * 256) x) by
    simp only [BitOp.apply, Nat.lor_comm]]
  exact or_i64 _ _ 8 (by lia) (by norm_num) hx0 (by norm_num; lia) (by norm_num; lia)

theorem stored_val (d : List Int) (h s : Int) (hs : 0 ≤ s) :
    sstored d h s = if s + 32 ≤ 8 * d.length ∧ bits d s 16 + bits d (s + 16) 16 = 65535 ∧
        s + 32 + 8 * bits d s 16 ≤ 8 * d.length then
      (s + 32 + 8 * bits d s 16, (if bit d h = 1 then -2 else -1), 3, bits d s 16, (s + 32) / 8 + 1)
    else (h, -1, -1, 0, 0) := by
  unfold sstored
  rw [Specs.inflate_stored, Int.fdiv_eq_ediv_of_nonneg _ (by decide)]
  have := bits_nonneg d s 16
  split_ifs <;> first
    | rfl
    | (simp only [Specs.inflate_fits] at *; exfalso; lia)
    | (rw [Specs.inflate_error]; done)

theorem and_low_i64 (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 62) (k : Nat) (hk : k ≤ 62) (m : Int) (hm : m = 2 ^ k - 1) :
    IntTy.i64.wrap (BitOp.apply .i64 .and x m) = x % 2 ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, x = n := ⟨x.toNat, by lia⟩
  have hp : (1 : Int) ≤ 2 ^ k := one_le_pow₀ (by lia)
  have hpk : (2 : Int) ^ k ≤ 2 ^ 62 := pow_le_pow_right₀ (by lia) hk
  subst hm
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  rw [Int.emod_eq_of_lt (by lia) (by lia), Int.emod_eq_of_lt (by lia) (by lia), Int.toNat_natCast,
    show ((2 : Int) ^ k - 1).toNat = 2 ^ k - 1 by
      have : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
      lia, Nat.and_two_pow_sub_one_eq_mod]
  have hm : n % 2 ^ k < 2 ^ 62 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by lia) hk)
  have hm' : ((n % 2 ^ k : Nat) : Int) < 2 ^ 62 := by exact_mod_cast hm
  rw [i64_wrap_of _ (by lia) (by lia)]
  push_cast
  rfl

theorem stored_ok (buf : List Int) (nin q ia : Int) (hb : ∀ x ∈ buf, IntTy.u8.InRange x) (h0 : 0 ≤ nin)
    (hn : nin ≤ buf.length) (h1 : 3 ≤ q) (hia : ia - 1 = (q + 7) / 8) (h3 : ia + 3 ≤ nin) (L NL : Int)
    (hL : L = buf⟦ia⟧ + 256 * buf⟦ia + 1⟧) (hNL : NL = buf⟦ia + 2⟧ + 256 * buf⟦ia + 3⟧) :
    (L + NL = 65535 → ia + 4 + L - 1 ≤ nin →
      (sstoredAt (buf.take nin.toNat) (q - 3)).2.2.1 = 3 ∧
      (sstoredAt (buf.take nin.toNat) (q - 3)).1 = 8 * (ia + 4 + L - 1) ∧
      (sstoredAt (buf.take nin.toNat) (q - 3)).2.2.2.1 = L ∧
      (sstoredAt (buf.take nin.toNat) (q - 3)).2.2.2.2 = ia + 4) ∧
    (¬(L + NL = 65535 ∧ ia + 4 + L - 1 ≤ nin) →
      (sstoredAt (buf.take nin.toNat) (q - 3)).2.2.1 = -1) := by
  have hd := length_take_toNat buf nin h0 hn
  have hsk : salign q = 8 * (ia - 1) := by rw [align_eq]; lia
  rw [sstoredAt_eq]
  have hb1 := bits16 buf nin ia hb h0 hn (by lia) (by lia)
  have hb2 := bits16 buf nin (ia + 2) hb h0 hn (by lia) (by lia)
  rw [show 8 * (ia + 2 - 1) = 8 * (ia - 1) + 16 by ring, show ia + 2 + 1 = ia + 3 by ring] at hb2
  rw [hsk, stored_val _ _ _ (by lia), hb1, hb2, hd, ← hL, ← hNL]
  constructor
  · intro e1 e2
    rw [if_pos ⟨by lia, e1, by lia⟩]
    refine ⟨rfl, by simp only; ring, rfl, by simp only; lia⟩
  · intro hne
    rw [if_neg (by intro h; exact hne ⟨h.2.1, by lia⟩)]

theorem stored_short (buf : List Int) (nin q ia : Int) (h0 : 0 ≤ nin) (hn : nin ≤ buf.length) (h1 : 3 ≤ q)
    (hq : q ≤ 8 * nin) (hia : ia - 1 = (q + 7) / 8) (h3 : nin < ia + 3) :
    (sstoredAt (buf.take nin.toNat) (q - 3)).2.2.1 = -1 := by
  have hd := length_take_toNat buf nin h0 hn
  have hsk : salign q = 8 * (ia - 1) := by rw [align_eq]; lia
  rw [sstoredAt_eq, hsk, stored_val _ _ _ (by lia), if_neg (by rw [hd]; lia)]

theorem storedOut_snoc (d : List Int) (b k : Int) (hk : 0 ≤ k) :
    storedOut d b (k + 1) = storedOut d b k ++ [sbyte d (b + k)] := by
  unfold storedOut
  rw [show k + 1 - 1 = (k - 1) + 1 by ring, irange_snoc (by lia), List.map_append]
  simp only [List.map_cons, List.map_nil]
  rw [show k - 1 + 1 = k by ring]

theorem byte_rng (buf : List Int) (hb : ∀ x ∈ buf, IntTy.u8.InRange x) (j : Int) (h1 : 1 ≤ j) (h2 : j ≤ buf.length) :
    0 ≤ buf⟦j⟧ ∧ buf⟦j⟧ < 256 := by
  have := hb _ (idx_mem h1 h2)
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false] at this
  constructor <;> lia

theorem stored_step {buf old : List Int} {nin ip0 cnt0 ip op0 len k : Int}
    (hl : StoredLoop buf old nin ip0 cnt0 ip op0 len k) (hk : k < len) :
    StoredLoop (buf⟦op0 + k ↦ buf⟦ip + k⟧⟧) old nin ip0 cnt0 ip op0 len (k + 1) := by
  obtain ⟨s1, s2, s3, s4, hlen, hin, hn0, hnl, hlo, hhi, hip1, hipn, hopl, hoph, hbl, hadv, hout⟩ := hl
  have hd := length_take_toNat old nin hn0 hnl
  have hv : buf⟦ip + k⟧ = sbyte (old.take nin.toNat) (ip + k) := by
    rw [← take_idx' buf nin _ hn0 (by lia) (by lia), hin, byte_eq _ _ (by lia) (by rw [hd]; lia)]
  refine ⟨s1, s2, s3, s4, by rw [length_iset, hlen], ?_, hn0, hnl, by lia, by lia, hip1, hipn, hopl, hoph, hbl, hadv, ?_⟩
  · rw [take_iset_of_lt _ _ _ _ (by lia), hin]
  · rw [show op0 + (k + 1) = op0 + k + 1 by ring, outOf_write _ _ _ _ hn0 (by lia) (by lia), hout, hv,
      storedOut_snoc _ _ _ hlo, List.append_assoc]

end Inflate
