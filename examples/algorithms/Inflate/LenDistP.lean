import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

set_option maxHeartbeats 800000 in
theorem inflate_lendist__inbounds.proof : inflate_lendist__inbounds.Obligations := by
  vjl_auto2
  all_goals
    have hB := u64_bounds bb_range
    have hxb := ldX_bound e
    have hX := ldX_eq e pre₁ (by norm_num; vjl_lia)
    have hBn : bb.toNat < 2 ^ 64 := by have : bb < 2 ^ 64 := hB.2; vjl_lia
    have hb1 := lshr64n bb.toNat (ldX e) hBn hxb.1 (by vjl_lia)
    rw [show ((bb.toNat : Nat) : Int) = bb by vjl_lia] at hb1
    simp only [hX, hb1] at *
  all_goals
    have hm := and_low_u64 bb hB.1 hB.2 (ldX e).toNat (by vjl_lia)
    have he16 := lshr_u32 e 16 pre₁ (by norm_num; vjl_lia) (by vjl_lia) (by vjl_lia)
    rw [show (2 : Int) ^ (16 : Int).toNat = 65536 from rfl] at he16
    have hsx := shl1_u64 (ldX e) hxb.1 (by vjl_lia)
    have hpx : (2 : Int) ^ (ldX e).toNat ≤ 32 := by
      calc (2 : Int) ^ (ldX e).toNat ≤ 2 ^ 5 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
        _ = 32 := by norm_num
    have hpx1 : (1 : Int) ≤ 2 ^ (ldX e).toNat := one_le_pow₀ (by vjl_lia)
    have hmask := u64_mask (ldX e).toNat (by vjl_lia)
    simp only [he16, hsx] at *
    simp only [hmask, hm] at *
    have hmd : 0 ≤ bb % 2 ^ (ldX e).toNat ∧ bb % 2 ^ (ldX e).toNat < 2 ^ (ldX e).toNat :=
      ⟨Int.emod_nonneg _ (by vjl_lia), Int.emod_lt_of_pos _ (by vjl_lia)⟩
    have hB1 : bb.toNat / 2 ^ (ldX e).toNat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hBn
  all_goals try (
    rw [Int.toNat_natCast] at inflate_distsym__inbounds_post
    have hv := idec_val distcount distsorted sorted_sym (bb.toNat / 2 ^ (ldX e).toNat) 1 15
    have hf := tabE1_fields _ (by rcases hv with h | h; left; exact h; right; vjl_lia)
    rw [← inflate_distsym__inbounds_post] at hf
    have h31 : IntTy.u32.wrap (BitOp.apply .u32 .and res 31) = res % 32 := by
      rw [show (31 : Int) = 2 ^ 5 - 1 by norm_num, and_low_u32 _ (by lia) (by lia) 5 (by lia)]; norm_num
    have h8 : IntTy.u32.wrap (BitOp.apply .u32 .and (IntTy.u32.wrap (BitOp.apply .u32 .lshr res 8)) 3) =
        res / 256 % 4 := by
      rw [lshr_u32 _ _ (by lia) (by lia) (by lia) (by lia), show (3 : Int) = 2 ^ 2 - 1 by norm_num,
        and_low_u32 _ (Int.ediv_nonneg (by lia) (by positivity)) (by have := Int.ediv_le_self (2 ^ (8 : Int).toNat) hf.1; lia)
          2 (by vjl_lia)]
      (try simp only [show (2 : Int) ^ (8 : Int).toNat = 256 from rfl, show (2 : Int) ^ (10 : Int).toNat = 1024 from rfl, show (2 : Int) ^ (16 : Int).toNat = 65536 from rfl]) <;> (try norm_num)
    have h10 : IntTy.u32.wrap (BitOp.apply .u32 .and (IntTy.u32.wrap (BitOp.apply .u32 .lshr res 10)) 31) =
        res / 1024 % 32 := by
      rw [lshr_u32 _ _ (by lia) (by lia) (by lia) (by lia), show (31 : Int) = 2 ^ 5 - 1 by norm_num,
        and_low_u32 _ (Int.ediv_nonneg (by lia) (by positivity)) (by have := Int.ediv_le_self (2 ^ (10 : Int).toNat) hf.1; lia)
          5 (by vjl_lia)]
      (try simp only [show (2 : Int) ^ (8 : Int).toNat = 256 from rfl, show (2 : Int) ^ (10 : Int).toNat = 1024 from rfl, show (2 : Int) ^ (16 : Int).toNat = 65536 from rfl]) <;> (try norm_num)
    have h16 : IntTy.u32.wrap (BitOp.apply .u32 .lshr res 16) = res / 65536 := by
      rw [lshr_u32 _ _ (by lia) (by lia) (by lia) (by lia)]; (try simp only [show (2 : Int) ^ (8 : Int).toNat = 256 from rfl, show (2 : Int) ^ (10 : Int).toNat = 1024 from rfl, show (2 : Int) ^ (16 : Int).toNat = 65536 from rfl]) <;> (try norm_num)
    simp only [h31, h8, h10, h16] at *
    have hl32 : 0 ≤ res % 32 ∧ res % 32 < 32 := ⟨Int.emod_nonneg _ (by vjl_lia), Int.emod_lt_of_pos _ (by vjl_lia)⟩
    have hy32 : 0 ≤ res / 1024 % 32 ∧ res / 1024 % 32 < 32 := ⟨Int.emod_nonneg _ (by vjl_lia), Int.emod_lt_of_pos _ (by vjl_lia)⟩
    have hs1 := lshr64n _ (res % 32) hB1 hl32.1 (by vjl_lia)
    have hB2 : bb.toNat / 2 ^ (ldX e).toNat / 2 ^ (res % 32).toNat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) hB1
    have hmk := and_low_u64 ((bb.toNat / 2 ^ (ldX e).toNat / 2 ^ (res % 32).toNat : Nat) : Int)
      (by positivity) (by exact_mod_cast hB2) (res / 1024 % 32).toNat (by vjl_lia)
    have hs2 := lshr64n _ (res / 1024 % 32) hB2 hy32.1 (by vjl_lia)
    have hsy := shl1_u64 (res / 1024 % 32) hy32.1 (by vjl_lia)
    have hpy : (2 : Int) ^ (res / 1024 % 32).toNat ≤ 2 ^ 31 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
    have hpy1 : (1 : Int) ≤ 2 ^ (res / 1024 % 32).toNat := one_le_pow₀ (by vjl_lia)
    have hym := u64_mask (res / 1024 % 32).toNat (by vjl_lia)
    try simp only [hs1, hmk, hs2, hsy, hym] at *)
  case «inflate_lendist__inbounds.entry.post(_,_,_,_,0).4» =>
    unfold ldUsed ldDist ldR
    generalize hr : idec distcount distsorted (bb.toNat / 2 ^ (ldX e).toNat) 1 15 = r at *
    obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hf
    have hz1 : ¬res % 32 = 0 := by with_reducible assumption
    have hz2 : ¬res / 256 % 4 = 3 := by with_reducible assumption
    have hne : r.2 ≠ 0 := by rw [← hf2]; exact hz1
    have h30 : r.1 < 30 := by
      have := hf3 hne
      by_contra hc
      rw [if_neg hc] at this
      exact hz2 this
    obtain ⟨hy, hbase⟩ := hf4 hne h30
    have hv' : 0 ≤ r.1 ∧ r.1 < 320 ∧ 1 ≤ r.2 ∧ r.2 ≤ 15 := by
      rcases hv with h | h
      · rw [h] at hne; exact absurd rfl hne
      · exact ⟨h.1, h.2.1, by have := h.2.2.1; vjl_lia, by have := h.2.2.2; vjl_lia⟩
    have hdx := dextra_bound r.1 hv'.1 (by vjl_lia)
    rw [hf2, hy, hbase]
    intro _
    refine ⟨rfl, ?_, ?_⟩
    · push_cast; rfl
    · rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, ← pow_add, ← pow_add,
        show (ldX e + r.2 + dextraL r.1).toNat = (ldX e).toNat + r.2.toNat + (dextraL r.1).toNat by vjl_lia, Nat.add_assoc]
  all_goals first
    | exact i64_in (by positivity) (by vjl_lia)
    | exact i64_in (by vjl_lia) (by vjl_lia)
    | exact u64_in (by vjl_lia) (by vjl_lia)
    | (unfold ldLen; rw [show bb = ((bb.toNat : Nat) : Int) by vjl_lia]; push_cast; rw [Int.toNat_natCast]; rfl)
    | (intro _; refine ⟨hxb.1, by vjl_lia, by positivity, by exact_mod_cast hB1⟩)
    | skip
  all_goals first
    | (unfold ldLen; congr 1; push_cast; rw [Int.toNat_of_nonneg hB.1])
    | (have hq0 : 0 ≤ ((bb.toNat / 2 ^ (ldX e).toNat / 2 ^ (res % 32).toNat : Nat) : Int) % 2 ^ (res / 1024 % 32).toNat :=
         Int.emod_nonneg _ (by vjl_lia)
       have hq1 : ((bb.toNat / 2 ^ (ldX e).toNat / 2 ^ (res % 32).toNat : Nat) : Int) % 2 ^ (res / 1024 % 32).toNat <
           2 ^ (res / 1024 % 32).toNat := Int.emod_lt_of_pos _ (by vjl_lia)
       have hr0 : 0 ≤ res / 65536 := Int.ediv_nonneg (by lia) (by lia)
       have hr1 : res / 65536 < 65536 := by lia
       exact i64_in (by vjl_lia) (by vjl_lia))
    | (unfold ldR
       obtain ⟨hf0, hf1, hf2, hf3, hf4⟩ := hf
       constructor
       · intro h
         first
           | exact absurd h (by decide)
           | (have hz1 : ¬res % 32 = 0 := by with_reducible assumption
              have hz2 : ¬res / 256 % 4 = 3 := by with_reducible assumption
              have hne : (idec distcount distsorted (bb.toNat / 2 ^ (ldX e).toNat) 1 15).2 ≠ 0 := by rw [← hf2]; exact hz1
              refine ⟨hne, ?_⟩
              by_contra hc
              have := hf3 hne
              rw [if_neg hc] at this
              exact hz2 this)
       · intro ⟨h1, h2⟩
         first
           | (have hz : res % 32 = 0 := by with_reducible assumption
              exact absurd (hf2 ▸ hz) h1)
           | (have hz : res / 256 % 4 = 3 := by with_reducible assumption
              have := hf3 h1
              rw [if_pos h2] at this
              lia)
           | trivial)
    | skip

end Inflate
