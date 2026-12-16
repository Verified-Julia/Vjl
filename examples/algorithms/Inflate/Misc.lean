import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem lb_and (i : Int) (h0 : 0 ≤ i) (h : i ≤ 28) : IntTy.i64.wrap (BitOp.apply .i64 .and i 3) = i % 4 := by
  rw [and_low_i64 i h0 (by vjl_lia) 2 (by norm_num) 3 (by norm_num)]
  norm_num

theorem db_and (i : Int) (h0 : 0 ≤ i) (h : i ≤ 29) : IntTy.i64.wrap (BitOp.apply .i64 .and i 1) = i % 2 := by
  rw [and_low_i64 i h0 (by vjl_lia) 1 (by norm_num) 1 (by norm_num)]
  norm_num

theorem lb_shr (i : Int) (h0 : 4 ≤ i) (h : i ≤ 28) : IntTy.i64.wrap (BitOp.apply .i64 .ashr (i - 4) 2) = (i - 4) / 4 := by
  rw [ashr_i64 (i - 4) 2 (by vjl_lia) (by vjl_lia) (by norm_num) (by norm_num)]
  norm_num

theorem db_shr (i : Int) (h0 : 0 ≤ i) (h : i ≤ 29) : IntTy.i64.wrap (BitOp.apply .i64 .ashr i 1) = i / 2 := by
  rw [ashr_i64 i 1 h0 (by vjl_lia) (by norm_num) (by norm_num)]
  norm_num

theorem lb_val (i : Int) (h0 : 8 ≤ i) (h : i ≤ 27) :
    IntTy.i64.wrap (BitOp.apply .i64 .shl (4 + IntTy.i64.wrap (BitOp.apply .i64 .and i 3))
      (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .ashr (i - 4) 2)))) = (4 + i % 4) * 2 ^ ((i - 4) / 4).toNat := by
  have hp : (2 : Int) ^ ((i - 4) / 4).toNat ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) (by vjl_lia)
  have hm : 0 ≤ i % 4 ∧ i % 4 ≤ 3 := ⟨by vjl_lia, by vjl_lia⟩
  rw [lb_and i (by vjl_lia) (by vjl_lia), lb_shr i (by vjl_lia) (by vjl_lia), u8_wrap_of _ (by vjl_lia) (by vjl_lia),
    shl_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia)
      (lt_of_le_of_lt (mul_le_mul (show 4 + i % 4 ≤ 7 by vjl_lia) hp (pow_nonneg (by norm_num) _) (by norm_num)) (by norm_num))]

theorem db_val (i : Int) (h0 : 4 ≤ i) (h : i ≤ 29) :
    IntTy.i64.wrap (BitOp.apply .i64 .shl (2 + IntTy.i64.wrap (BitOp.apply .i64 .and i 1))
      (IntTy.u8.wrap (IntTy.i64.wrap (BitOp.apply .i64 .ashr i 1) - 1))) = (2 + i % 2) * 2 ^ (i / 2 - 1).toNat := by
  have hp : (2 : Int) ^ (i / 2 - 1).toNat ≤ 2 ^ 13 := pow_le_pow_right₀ (by norm_num) (by vjl_lia)
  have hm : 0 ≤ i % 2 ∧ i % 2 ≤ 1 := ⟨by vjl_lia, by vjl_lia⟩
  rw [db_and i (by vjl_lia) (by vjl_lia), db_shr i (by vjl_lia) (by vjl_lia), u8_wrap_of _ (by vjl_lia) (by vjl_lia),
    shl_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia)
      (lt_of_le_of_lt (mul_le_mul (show 2 + i % 2 ≤ 3 by vjl_lia) hp (pow_nonneg (by norm_num) _) (by norm_num)) (by norm_num))]

theorem lb_bound (i : Int) (h0 : 8 ≤ i) (h : i ≤ 27) : (4 + i % 4) * 2 ^ ((i - 4) / 4).toNat ≤ 7 * 2 ^ 5 := by
  have hp : (2 : Int) ^ ((i - 4) / 4).toNat ≤ 2 ^ 5 := pow_le_pow_right₀ (by norm_num) (by vjl_lia)
  exact mul_le_mul (show 4 + i % 4 ≤ 7 by vjl_lia) hp (pow_nonneg (by norm_num) _) (by norm_num)

theorem db_bound (i : Int) (h0 : 4 ≤ i) (h : i ≤ 29) : (2 + i % 2) * 2 ^ (i / 2 - 1).toNat ≤ 3 * 2 ^ 13 := by
  have hp : (2 : Int) ^ (i / 2 - 1).toNat ≤ 2 ^ 13 := pow_le_pow_right₀ (by norm_num) (by vjl_lia)
  exact mul_le_mul (show 2 + i % 2 ≤ 3 by vjl_lia) hp (pow_nonneg (by norm_num) _) (by norm_num)

theorem inflate_lbase__inbounds.proof : inflate_lbase__inbounds.Obligations := by
  vjl_auto2
  all_goals
    simp only [Obl]
  all_goals first
    | (unfold lbaseL; split_ifs <;> vjl_lia)
    | (rw [lb_and i pre₁ pre₂]; exact i64_in (by vjl_lia) (by vjl_lia))
    | (have h8 : ¬i < 8 := by with_reducible assumption
       have h28 : ¬i = 28 := by with_reducible assumption
       have hb := lb_bound i (by vjl_lia) (by vjl_lia)
       have : 0 ≤ (4 + i % 4) * 2 ^ ((i - 4) / 4).toNat := mul_nonneg (by vjl_lia) (pow_nonneg (by norm_num) _)
       rw [lb_val i (by vjl_lia) (by vjl_lia)]
       first
         | exact i64_in (by vjl_lia) (by vjl_lia)
         | (unfold lbaseL; rw [if_neg h8, if_neg h28]))

theorem inflate_lextra__inbounds.proof : inflate_lextra__inbounds.Obligations := by
  vjl_auto2
  all_goals
    simp only [Obl]
  all_goals first
    | (unfold lextraL; split_ifs <;> vjl_lia)
    | (rw [lb_shr i (by vjl_lia) pre₂]; unfold lextraL; split_ifs <;> vjl_lia)

theorem inflate_dbase__inbounds.proof : inflate_dbase__inbounds.Obligations := by
  vjl_auto2
  all_goals
    simp only [Obl]
  all_goals first
    | (unfold dbaseL; split_ifs <;> vjl_lia)
    | (rw [db_shr i pre₁ pre₂]; exact i64_in (by vjl_lia) (by vjl_lia))
    | (have h4 : ¬i < 4 := by with_reducible assumption
       have hb := db_bound i (by vjl_lia) pre₂
       have : 0 ≤ (2 + i % 2) * 2 ^ (i / 2 - 1).toNat := mul_nonneg (by vjl_lia) (pow_nonneg (by norm_num) _)
       rw [db_val i (by vjl_lia) pre₂]
       first
         | exact i64_in (by vjl_lia) (by vjl_lia)
         | (unfold dbaseL; rw [if_neg h4]))

theorem inflate_dextra__inbounds.proof : inflate_dextra__inbounds.Obligations := by
  vjl_auto2
  all_goals
    simp only [Obl]
  all_goals first
    | (unfold dextraL; split_ifs <;> vjl_lia)
    | (rw [db_shr i pre₁ pre₂]; first | exact i64_in (by vjl_lia) (by vjl_lia) | (unfold dextraL; split_ifs <;> vjl_lia))

theorem u32_in {x : Int} (h0 : 0 ≤ x) (h : x ≤ 4294967295) : IntTy.u32.InRange x := by
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false]
  constructor <;> vjl_lia

theorem e16 : (2 : Int) ^ (16 : Int).toNat = 65536 := rfl

theorem e10 : (2 : Int) ^ (10 : Int).toNat = 1024 := rfl

theorem lit_small (s l : Int) (h0 : 0 ≤ s) (h1 : s < 320) (hl : 1 ≤ l) (hl' : l ≤ 15) :
    IntTy.i64.wrap (BitOp.apply .i64 .or (IntTy.i64.wrap (BitOp.apply .i64 .shl s 16)) l) = s * 65536 + l := by
  rw [shl_i64 _ _ (by vjl_lia) (by vjl_lia) h0 (by rw [e16]; vjl_lia), e16,
    or_i64 _ _ 5 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia)]

theorem lit_const (c l : Int) (hc : c = 512 ∨ c = 768) (hl : 1 ≤ l) (hl' : l ≤ 15) :
    IntTy.i64.wrap (BitOp.apply .i64 .or c l) = c + l := by
  rcases hc with rfl | rfl <;> exact or_i64 _ _ 5 (by vjl_lia) (by norm_num) (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia)

theorem shl16 (b : Int) (hb0 : 0 ≤ b) (hb : b ≤ 24577) : IntTy.i64.wrap (BitOp.apply .i64 .shl b 16) = b * 65536 := by
  rw [shl_i64 _ _ (by vjl_lia) (by vjl_lia) hb0 (by rw [e16]; vjl_lia), e16]

theorem shl10 (x : Int) (hx0 : 0 ≤ x) (hx : x ≤ 13) : IntTy.i64.wrap (BitOp.apply .i64 .shl x 10) = x * 1024 := by
  rw [shl_i64 _ _ (by vjl_lia) (by vjl_lia) hx0 (by rw [e10]; vjl_lia), e10]

theorem lit_len (b x l : Int) (hb0 : 0 ≤ b) (hb : b ≤ 24577) (hx0 : 0 ≤ x) (hx : x ≤ 13) (hl : 1 ≤ l)
    (hl' : l ≤ 15) (k : Int) (hk : k = 0 ∨ k = 256) :
    IntTy.i64.wrap (BitOp.apply .i64 .or (IntTy.i64.wrap (BitOp.apply .i64 .or
      (IntTy.i64.wrap (BitOp.apply .i64 .or (IntTy.i64.wrap (BitOp.apply .i64 .shl b 16))
        (IntTy.i64.wrap (BitOp.apply .i64 .shl x 10)))) k)) l) = b * 65536 + x * 1024 + k + l := by
  rw [shl16 b hb0 hb, shl10 x hx0 hx,
    or_i64 (b * 65536) (x * 1024) 16 (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia),
    or_i64 (b * 65536 + x * 1024) k 9 (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia),
    or_i64 (b * 65536 + x * 1024 + k) l 5 (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia)]

theorem dist_len (b x l : Int) (hb0 : 0 ≤ b) (hb : b ≤ 24577) (hx0 : 0 ≤ x) (hx : x ≤ 13) (hl : 1 ≤ l)
    (hl' : l ≤ 15) :
    IntTy.i64.wrap (BitOp.apply .i64 .or
      (IntTy.i64.wrap (BitOp.apply .i64 .or (IntTy.i64.wrap (BitOp.apply .i64 .shl b 16))
        (IntTy.i64.wrap (BitOp.apply .i64 .shl x 10)))) l) = b * 65536 + x * 1024 + l := by
  rw [shl16 b hb0 hb, shl10 x hx0 hx,
    or_i64 (b * 65536) (x * 1024) 16 (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia),
    or_i64 (b * 65536 + x * 1024) l 5 (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia) (by norm_num <;> vjl_lia) (by vjl_lia)]

theorem inflate_lit_entry__inbounds.proof : inflate_lit_entry__inbounds.Obligations := by
  vjl_auto2
  case «inflate_lit_entry__inbounds.entry.post(s,l)» =>
    rw [lit_small _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]; unfold litE; rw [if_pos (by vjl_lia)]
  case «inflate_lit_entry__inbounds.entry.post(l)» =>
    rw [lit_const _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia)]; unfold litE; rw [if_neg (by vjl_lia), if_pos (by vjl_lia)]
  case «inflate_lit_entry__inbounds.entry.convert.u32(res,l)» =>
    have b1 := lbase_bound (s - 257) (by vjl_lia) (by vjl_lia)
    have b2 := lextra_bound (s - 257) (by vjl_lia) (by vjl_lia)
    subst inflate_lbase__inbounds_post inflate_lextra__inbounds_post
    rw [lit_len _ _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) 256 (by vjl_lia)]
    exact u32_in (by vjl_lia) (by vjl_lia)
  case «inflate_lit_entry__inbounds.entry.post(res,l)» =>
    have b1 := lbase_bound (s - 257) (by vjl_lia) (by vjl_lia)
    have b2 := lextra_bound (s - 257) (by vjl_lia) (by vjl_lia)
    subst inflate_lbase__inbounds_post inflate_lextra__inbounds_post
    rw [lit_len _ _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) 256 (by vjl_lia)]
    unfold litE; rw [if_neg (by vjl_lia), if_neg (by vjl_lia), if_pos (by vjl_lia)]
  case «inflate_lit_entry__inbounds.entry.post(l).2» =>
    rw [lit_const _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia)]; unfold litE; rw [if_neg (by vjl_lia), if_neg (by vjl_lia), if_neg (by vjl_lia)]

theorem inflate_dist_entry__inbounds.proof : inflate_dist_entry__inbounds.Obligations := by
  vjl_auto2
  case «inflate_dist_entry__inbounds.entry.convert.u32(res,l)» =>
    have b1 := dbase_bound s (by vjl_lia) (by vjl_lia)
    have b2 := dextra_bound s (by vjl_lia) (by vjl_lia)
    subst inflate_dbase__inbounds_post inflate_dextra__inbounds_post
    rw [dist_len _ _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    exact u32_in (by vjl_lia) (by vjl_lia)
  case «inflate_dist_entry__inbounds.entry.post(res,l)» =>
    have b1 := dbase_bound s (by vjl_lia) (by vjl_lia)
    have b2 := dextra_bound s (by vjl_lia) (by vjl_lia)
    subst inflate_dbase__inbounds_post inflate_dextra__inbounds_post
    rw [dist_len _ _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    unfold distE; rw [if_pos (by vjl_lia)]
  case «inflate_dist_entry__inbounds.entry.post(l)» =>
    rw [lit_const _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia)]; unfold distE; rw [if_neg (by vjl_lia)]

theorem inflate_cl_entry__inbounds.proof : inflate_cl_entry__inbounds.Obligations := by
  vjl_auto2
  all_goals first
    | (rw [lit_small _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]; exact u32_in (by vjl_lia) (by vjl_lia))
    | (rw [lit_small _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]; rfl)

theorem inflate_usable.proof : inflate_usable.Obligations := by
  vjl_auto2
  case «inflate_usable.entry.post(true)» =>
    rw [eq_comm, decide_eq_true_iff]; left; vjl_lia
  case «inflate_usable.entry.post(false)» =>
    rw [eq_comm, decide_eq_false_iff_not]
    simp only [Specs.huff_usable]
    vjl_lia
  case «inflate_usable.loop1.post(false)» =>
    rw [eq_comm, decide_eq_false_iff_not]
    simp only [Specs.huff_usable, Specs.huff_short]
    intro h
    rcases h with h | ⟨_, h⟩
    · lia
    · have := h (s + 1) (by rw [mem_irange, length_take_toNat _ _ (by vjl_lia) (by vjl_lia)]; vjl_lia)
      rw [idx_take _ _ _ (by vjl_lia) (by vjl_lia)] at this
      lia
  case «inflate_usable.loop1.inv.loop1.short» =>
    intro k h1 h2
    by_cases hk : k = s + 1
    · subst hk; vjl_lia
    · exact short k h1 (by vjl_lia)
  case «inflate_usable.loop1.post(true)» =>
    rw [eq_comm, decide_eq_true_iff]
    simp only [Specs.huff_usable, Specs.huff_short]
    by_cases h : room = 32768
    · left; vjl_lia
    · right
      refine ⟨by vjl_lia, ?_⟩
      intro k hk
      rw [mem_irange, length_take_toNat _ _ (by vjl_lia) (by vjl_lia)] at hk
      rw [idx_take _ _ _ (by vjl_lia) (by vjl_lia)]
      exact short k hk.1 (by vjl_lia)

end Inflate
