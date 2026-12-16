import Inflate.ClSteps

open Vjl

namespace Inflate

abbrev ORD : List Int := [16, 17, 18, 0, 8, 7, 9, 6, 10, 5, 11, 4, 12, 3, 13, 2, 14, 1, 15]

abbrev sncode (d : List Int) (h : Int) : Int := Specs.inflate_ncode d h

abbrev snlen (d : List Int) (h : Int) : Int := Specs.inflate_nlen d h

abbrev sndist (d : List Int) (h : Int) : Int := Specs.inflate_ndist d h

abbrev sclens (d : List Int) (h : Int) : List Int := Specs.inflate_cl_lengths d h

theorem ord_idx (j : Int) (h1 : 1 ≤ j) (h19 : j ≤ 19) : ORD⟦j⟧ = ordK (j - 1) := by
  interval_cases j <;> rfl

theorem cl_sum_prefix (d : List Int) (h k : Int) (n : Nat) (hn : n ≤ 19) :
    ((irange 1 19).map (fun j => if j ≤ (n : Int) then (if ordK (j - 1) = k then bits d (h + 14 + 3 * j) 3 else 0)
      else 0)).sum = clsum d (h + 17) n k := by
  induction n with
  | zero =>
    rw [sum_irange_zero _ (fun j h1 _ => by rw [if_neg (by lia)])]
    rfl
  | succ n ih =>
    have e : (fun j : Int => if j ≤ ((n + 1 : Nat) : Int) then (if ordK (j - 1) = k then bits d (h + 14 + 3 * j) 3 else 0)
        else 0) = fun j => (if j ≤ (n : Int) then (if ordK (j - 1) = k then bits d (h + 14 + 3 * j) 3 else 0) else 0) +
          (if j = ((n + 1 : Nat) : Int) then (if ordK (j - 1) = k then bits d (h + 14 + 3 * j) 3 else 0) else 0) := by
      funext j
      split_ifs <;> first | (exfalso; lia) | ring1
    rw [e, List.sum_map_add, ih (by lia), sum_irange_single _ (k := ((n + 1 : Nat) : Int)) ⟨by lia, by lia⟩
      (fun j _ _ hj => by rw [if_neg hj])]
    simp only [clsum, if_true]
    rw [show ((n + 1 : Nat) : Int) - 1 = (n : Int) by push_cast; ring,
      show h + 14 + 3 * ((n + 1 : Nat) : Int) = h + 17 + 3 * (n : Int) by push_cast; ring]

theorem cl_length_eq (d : List Int) (h k : Int) (hn0 : 0 ≤ sncode d h) (hn : sncode d h ≤ 19) :
    Specs.inflate_cl_length d h k ORD = clsum d (h + 17) (sncode d h).toNat k := by
  rw [Specs.inflate_cl_length, ← cl_sum_prefix d h k _ (by lia)]
  show ((irange 1 19).map _).sum = _
  congr 1
  apply List.map_congr_left
  intro j hj
  rw [mem_irange] at hj
  rw [ord_idx j hj.1 hj.2, show ((sncode d h).toNat : Int) = sncode d h by lia]
  by_cases h1 : j ≤ sncode d h
  · rw [if_pos h1]
    by_cases h2 : ordK (j - 1) = k
    · rw [if_pos ⟨h1, h2⟩, if_pos h2, show h + 14 + 3 * j = h + 14 + 3 * j from rfl]
    · rw [if_neg (fun h => h2 h.2), if_neg h2]
  · rw [if_neg (fun h => h1 h.1), if_neg h1]

theorem sclens_len (d : List Int) (h : Int) : (sclens d h).length = 19 := by
  simp [sclens, Specs.inflate_cl_lengths, irange]

theorem sclens_idx (d : List Int) (h k : Int) (hk0 : 0 ≤ k) (hk : k ≤ 18) (hn0 : 0 ≤ sncode d h) (hn : sncode d h ≤ 19) :
    (sclens d h)⟦k + 1⟧ = clsum d (h + 17) (sncode d h).toNat k := by
  unfold sclens
  rw [Specs.inflate_cl_lengths, show k + 1 = k - 0 + 1 by ring, idx_irange_map _ hk0 hk,
    cl_length_eq d h _ hn0 hn]

abbrev sdynend (d : List Int) (h : Int) : Int := Specs.inflate_dyn_end d h

abbrev sdynlen (d : List Int) (h k : Int) : Int := Specs.inflate_dyn_length d h k

abbrev sizesok (d : List Int) (h : Int) : Prop := Specs.inflate_dyn_sizes_ok d h

abbrev clok (d : List Int) (h : Int) : Prop := Specs.inflate_cl_ok d h

abbrev lensok (d : List Int) (h : Int) : Prop := Specs.inflate_lens_ok d h

theorem win_field {d : List Int} {b i c : Int} (win : Window d b i c) (s : Int) (k : Nat) (hs : 0 ≤ s)
    (hsk : s + k ≤ c) (m : Int) (hm : m = 2 ^ k - 1) :
    IntTy.u64.wrap (BitOp.apply .u64 .and (IntTy.u64.wrap (BitOp.apply .u64 .lshr b s)) m) =
      bits d (8 * (i - 1) - c + s) (k : Int) := by
  obtain ⟨W, hW1, hW2, hW3⟩ := window_nat win
  have hb := window_range win
  have hc := win.high
  rw [lshr_u64 _ _ hb.1 hb.2 hs (by lia)]
  have hq : ((b.toNat / 2 ^ s.toNat : Nat) : Int) < 2 ^ 64 := by
    have h1 : b.toNat / 2 ^ s.toNat ≤ b.toNat := Nat.div_le_self _ _
    have h2 : ((b.toNat / 2 ^ s.toNat : Nat) : Int) ≤ (b.toNat : Int) := by exact_mod_cast h1
    lia
  rw [and_mask_nat _ (by positivity) hq k (by lia) m hm, Int.toNat_natCast, hW3, streamBits_div _ _ _ _ (by lia),
    bits_of_mod _ _ (W - s.toNat) (k : Int) (by lia), show 8 * (i - 1) - c + ((s.toNat : Nat) : Int) =
      8 * (i - 1) - c + s by lia]
  rfl

theorem win_field0 {d : List Int} {b i c : Int} (win : Window d b i c) (k : Nat) (hk : k ≤ c) (m : Int)
    (hm : m = 2 ^ k - 1) : IntTy.u64.wrap (BitOp.apply .u64 .and b m) = bits d (8 * (i - 1) - c) (k : Int) := by
  have hb := window_range win
  have := win_field win 0 k le_rfl (by lia) m hm
  rwa [show IntTy.u64.wrap (BitOp.apply .u64 .lshr b 0) = b by
    rw [lshr_u64 _ _ hb.1 hb.2 le_rfl (by lia)]; simp; lia, add_zero] at this

theorem win_shift {d : List Int} {b i c : Int} (win : Window d b i c) (s : Int) (hs : 0 ≤ s) (hsc : s ≤ c) :
    Window d (IntTy.u64.wrap (BitOp.apply .u64 .lshr b s)) i (c - s) := by
  have hb := window_range win
  have hc := win.high
  rw [lshr_u64 _ _ hb.1 hb.2 hs (by lia)]
  exact window_shift win hs hsc

theorem bits_lt (d : List Int) (p : Int) (k : Nat) : 0 ≤ bits d p (k : Int) ∧ bits d p (k : Int) < 2 ^ k := by
  have := Contract.Library.lsbBits_lt d p k
  rw [Int.toNat_natCast] at this
  exact ⟨Contract.Library.lsbBits_nonneg d p k, this⟩

theorem hcount_big (L : List Int) (hL : ∀ k, 1 ≤ k → k ≤ L.length → L⟦k⟧ ≤ 7) (l : Int) (hl : 8 ≤ l) :
    hcount L l = 0 := by
  rw [← rank_full L L.length l le_rfl]
  have key : ∀ s : Nat, s ≤ L.length → hrank L s l = 0 := by
    intro s
    induction s with
    | zero => intro _; exact rank_nonpos _ _ _ le_rfl
    | succ s ih =>
      intro hs
      push_cast
      rw [rank_succ _ _ _ (by lia), ih (by lia)]
      have := hL (s + 1) (by lia) (by lia)
      rw [if_neg (by lia)]; rfl
  exact key _ le_rfl

theorem hcount_le (L : List Int) (l : Int) : 0 ≤ hcount L l ∧ hcount L l ≤ L.length := by
  rw [← rank_full L L.length l le_rfl]
  exact ⟨rank_nonneg _ _ _, rank_le _ _ _ (by lia)⟩

theorem startC_le_len (L C : List Int) (hC : ∀ l, 0 ≤ l → l ≤ 15 → C⟦l + 1⟧ = hcount L l) :
    startC C 16 ≤ L.length := by
  rw [startC_eq L C hC 16 le_rfl]
  exact rsum_le L L.length (by lia) _

end Inflate
