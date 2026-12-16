import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem ind_sum (v : Int) (w : Int → Int) (m : Nat) :
    ((irange 1 (m : Int)).map (fun k => if v = k then w k else 0)).sum = if 1 ≤ v ∧ v ≤ m then w v else 0 := by
  split_ifs with h
  · rw [sum_irange_single _ h (fun j _ _ hj => if_neg (Ne.symm hj))]
    simp
  · exact sum_irange_zero _ (fun j h1 h2 => if_neg (by rintro rfl; exact h ⟨h1, h2⟩))

theorem room_regroup (L : List Int) (s : Nat) (hs : (s : Int) ≤ L.length) :
    roomPre L s = ((irange 1 15).map (fun k => hrank L s k * 2 ^ (15 - k).toNat)).sum := by
  induction s with
  | zero =>
    rw [Nat.cast_zero, roomPre_zero]
    symm
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨k, _, rfl⟩ := List.mem_map.1 hx
    rw [rank_nonpos _ _ _ le_rfl, zero_mul]
  | succ s ih =>
    have ih' := ih (by vjl_lia)
    rw [show ((s + 1 : Nat) : Int) = (s : Int) + 1 by push_cast; ring, roomPre_succ _ _ (by vjl_lia), ih']
    have hterm : ∀ k ∈ irange 1 15, hrank L ((s : Int) + 1) k * 2 ^ (15 - k).toNat =
        hrank L s k * 2 ^ (15 - k).toNat + (if L⟦(s : Int) + 1⟧ = k then 2 ^ (15 - k).toNat else 0) := by
      intro k _
      rw [rank_succ _ _ _ (by vjl_lia)]
      by_cases h : L⟦(s : Int) + 1⟧ = k
      · rw [if_pos ⟨by vjl_lia, h⟩, if_pos h]; ring
      · rw [if_neg (fun hh => h hh.2), if_neg h]; ring
    rw [List.map_congr_left hterm, List.sum_map_add]
    have hi := ind_sum (L⟦(s : Int) + 1⟧) (fun k => 2 ^ (15 - k).toNat) 15
    simp only [Nat.cast_ofNat] at hi
    rw [hi]

theorem csum_one (L : List Int) : csum L 1 = 0 := by
  unfold csum
  rw [show (1 : Int) - 1 = 0 by norm_num, irange_empty (by norm_num)]
  rfl

theorem csum_succ (L : List Int) (l : Int) (h : 1 ≤ l) :
    csum L (l + 1) = csum L l + hcount L l * 2 ^ (15 - l).toNat := by
  unfold csum
  rw [show l + 1 - 1 = (l - 1) + 1 by ring, sum_irange_snoc _ (by vjl_lia)]
  try dsimp only
  rw [show l - 1 + 1 = l by ring]

theorem csum_full (L : List Int) : csum L 16 = hroom L := by
  have h := room_regroup L L.length le_rfl
  rw [roomPre_full] at h
  unfold csum
  rw [show (16 : Int) - 1 = 15 by norm_num, h]
  congr 1
  apply List.map_congr_left
  intro k _
  rw [rank_full _ _ _ le_rfl]

theorem inflate_counts!.proof : inflate_counts!.Obligations := by
  vjl_auto2
  case «inflate_counts!.loop1.inv.loop1.zero» =>
    intro k hk0 hk
    rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    split
    · rfl
    · exact zero k hk0 (by vjl_lia)
  case «inflate_counts!.loop1.inv.loop2.counts» =>
    intro k hk0 hk
    rw [rank_nonpos _ _ _ le_rfl]
    exact zero k hk0 (by vjl_lia)
  case «inflate_counts!.loop2.overflow.add(count,lens,s)» =>
    have hl := pre₅ (s + 1) (by vjl_lia) (by vjl_lia)
    rw [counts _ hl.1 hl.2]
    have := rank_le (lens.take n.toNat) s lens⟦s + 1⟧ low
    have := rank_nonneg (lens.take n.toNat) s lens⟦s + 1⟧
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_counts!.loop2.inv.loop2.counts» =>
    have hl := pre₅ (s + 1) (by vjl_lia) (by vjl_lia)
    intro k hk0 hk
    rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia), rank_succ _ _ _ low, idx_take _ _ _ (by vjl_lia) (by vjl_lia),
      length_take_toNat _ _ (by vjl_lia) (by vjl_lia)]
    by_cases he : k = lens⟦s + 1⟧
    · rw [if_pos (by vjl_lia), he, counts _ hl.1 hl.2, if_pos ⟨by vjl_lia, rfl⟩]
    · rw [if_neg (by vjl_lia), counts k hk0 hk, if_neg (by vjl_lia)]
      ring
  case «inflate_counts!.loop2.inv.loop3.counts» =>
    intro k hk0 hk
    rw [counts k hk0 hk, rank_full _ _ _ (by rw [length_take_toNat _ _ (by vjl_lia) (by vjl_lia)]; vjl_lia)]
  case «inflate_counts!.loop2.inv.loop3.room_eq» =>
    rw [room_def, csum_one]
  all_goals try (
    have hcb : ∀ k, 0 ≤ k → k ≤ 15 → 0 ≤ count⟦k + 1⟧ ∧ count⟦k + 1⟧ ≤ 320 := by
      intro k h0 h1
      rw [counts k h0 h1]
      have := hcount_le (lens.take n.toNat) k
      rw [length_take_toNat _ _ (by vjl_lia) (by vjl_lia)] at this
      constructor <;> vjl_lia
    have hcl := hcb l (by vjl_lia) (by vjl_lia)
    have hpw : (2 : Int) ^ (15 - l).toNat ≤ 2 ^ 14 := pow_le_pow_right₀ (by norm_num) (by vjl_lia)
    have hpw0 : (1 : Int) ≤ 2 ^ (15 - l).toNat := one_le_pow₀ (by norm_num)
    have hmul : count⟦l + 1⟧ * 2 ^ (15 - l).toNat ≤ 320 * 2 ^ 14 := by
      calc count⟦l + 1⟧ * 2 ^ (15 - l).toNat ≤ 320 * 2 ^ (15 - l).toNat :=
            mul_le_mul_of_nonneg_right hcl.2 (by positivity)
        _ ≤ 320 * 2 ^ 14 := by vjl_lia
    have hmul0 : 0 ≤ count⟦l + 1⟧ * 2 ^ (15 - l).toNat := mul_nonneg hcl.1 (by positivity)
    rw [u8_wrap_of _ (by vjl_lia) (by vjl_lia), shl_i64 _ _ (by vjl_lia) (by vjl_lia) hcl.1 (by vjl_lia)])
  case «inflate_counts!.loop3.overflow.add(room,count,l)» =>
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_counts!.loop3.inv.loop3.room_eq» =>
    rw [room_eq, csum_succ _ _ low, counts l (by vjl_lia) (by vjl_lia)]
  case «inflate_counts!.loop3.inv.loop3.room_nonneg» => vjl_lia
  case «inflate_counts!.loop3.inv.loop3.room_le» => vjl_lia
  case «inflate_counts!.loop3.post(room).3» =>
    rw [room_eq, show l = 16 by vjl_lia, csum_full]

end Inflate
