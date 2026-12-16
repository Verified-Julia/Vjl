import Inflate.Program
import Inflate.ClSteps

open Vjl Vjl.Logic

namespace Inflate

set_option maxHeartbeats 400000 in
theorem inflate_lens!.proof : inflate_lens!.Obligations := by
  vjl_auto2 keep
  all_goals
    try (rename LensLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hinv)
    try (rename RepLoop _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => hrep)
    try dsimp only at *
  all_goals try (
    have hb := window_range inflate_refill_post₁
    have hm7 := and_mask_nat b1 hb.1 hb.2 7 (by vjl_lia) 127 (by norm_num)
    have hq : b1.toNat % 2 ^ 7 < 2 ^ 7 := Nat.mod_lt _ (by positivity)
    have hq' : ((b1.toNat % 2 ^ 7 : Nat) : Int) < 128 := by exact_mod_cast hq
    have hq0 : (0 : Int) ≤ ((b1.toNat % 2 ^ 7 : Nat) : Int) := by positivity
    rw [hm7]
    first
      | exact i64_in (by vjl_lia) (by vjl_lia)
      | (rw [pre₁₀.tab_len]; constructor <;> push_cast <;> vjl_lia))
  all_goals try (
    have hb := window_range inflate_refill_post₁
    simp only [cltab_entry pre₁₀ pre₁₁ b1 hb.1 hb.2] at *
    have hv := idec_val clcount clsorted pre₁₀.sorted_sym b1.toNat 1 15
    generalize hr : idec clcount clsorted b1.toNat 1 15 = r at *
    have hf := tabE2_fields r (by rcases hv with h | h; left; exact h; right; vjl_lia)
    obtain ⟨g1, _, _, _⟩ := u32_fields (tabE 2 r) hf.1 hf.2.1
    have g16 : IntTy.u32.wrap (BitOp.apply .u32 .lshr (tabE 2 r) 16) = tabE 2 r / 65536 := by
      rw [lshr_u32 _ _ hf.1 hf.2.1 (by vjl_lia) (by vjl_lia)]; rfl
    simp only [g1, g16, hf.2.2.1] at *
    have hr2 : 0 ≤ r.2 ∧ r.2 ≤ 15 := by rcases hv with h | h; rw [h]; vjl_lia; vjl_lia
    have hs1 := lshr_b b1 r.2 hb.1 hb.2 hr2.1 (by vjl_lia)
    simp only [hs1] at *)
  all_goals try (
    have h2 : ¬r.2 = 0 := by with_reducible assumption
    simp only [hf.2.2.2 h2] at *)
  all_goals try (
    have hB0 : (0 : Int) ≤ ((b1.toNat / 2 ^ r.2.toNat : Nat) : Int) := by positivity
    have hB1 : ((b1.toNat / 2 ^ r.2.toNat : Nat) : Int) < 2 ^ 64 := by
      have h1 : b1.toNat / 2 ^ r.2.toNat ≤ b1.toNat := Nat.div_le_self _ _
      have h3 : (b1.toNat : Int) < 2 ^ 64 := by vjl_lia
      have h4 : ((b1.toNat / 2 ^ r.2.toNat : Nat) : Int) ≤ (b1.toNat : Int) := by exact_mod_cast h1
      vjl_lia
    simp only [and_mask_nat _ hB0 hB1 (2 : Int).toNat (by decide) 3 (by decide),
      and_mask_nat _ hB0 hB1 (3 : Int).toNat (by decide) 7 (by decide),
      and_mask_nat _ hB0 hB1 (7 : Int).toNat (by decide) 127 (by decide),
      lshr_u64 _ 2 hB0 hB1 (by vjl_lia) (by vjl_lia), lshr_u64 _ 3 hB0 hB1 (by vjl_lia) (by vjl_lia),
      lshr_u64 _ 7 hB0 hB1 (by vjl_lia) (by vjl_lia), Int.toNat_natCast] at *)
  case «inflate_lens!.entry.inv.loop1» =>
    refine ⟨rfl, pre₈, pre₆, Or.inr ⟨rfl, rfl⟩, pre₄, le_rfl, by vjl_lia, le_rfl, by vjl_lia, pre₅, le_rfl, fun CL hcan => ?_,
      fun k k0 k1 => by vjl_lia⟩
    exact ⟨cl_start_state _ nin _ CL clcount clsorted hcan (length_take_toNat buf nin pre₁ pre₂) pre₅ m pre₇, fun _ k k0 k1 => by vjl_lia⟩
  case «inflate_lens!.loop1.post(b1,i1,c1,-1)» =>
    have hfar : nin + 9 < i1 := by with_reducible assumption
    exact ⟨hinv.len, by simp, fun h => absurd h (by decide), fun _ => ll_far hinv inflate_refill_post₁ inflate_refill_post₃ hfar⟩
  case «inflate_lens!.loop1.post(b1,i1,c1,-1).2» =>
    have hi : i < m := by with_reducible assumption
    have h0 : r.2 = 0 := by with_reducible assumption
    exact ⟨hinv.len, by simp, fun h => absurd h (by decide), fun _ => ll_none hinv pre₁ pre₂ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ hi (by rw [hr]; exact h0)⟩
  case «inflate_lens!.loop1.inv.loop1» =>
    have hi : i < m := by with_reducible assumption
    have hs : r.1 < 16 := by with_reducible assumption
    exact ll_lit hinv pre₁ pre₂ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ (by vjl_lia) pre₁₀.sorted_sym hi r hr.symm h2 hs
  case «inflate_lens!.loop1.post(_,i1,_,-1)» =>
    have hi : i < m := by with_reducible assumption
    have hs16 : r.1 = 16 := by with_reducible assumption
    have hpv : prev < 0 := by with_reducible assumption
    exact ⟨hinv.len, by simp, fun h => absurd h (by decide),
      fun _ => ll_rep16_bad hinv pre₁ pre₂ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ hi (by rw [hr]; exact h2) (by rw [hr]; exact hs16) hpv⟩
  case «inflate_lens!.loop1.inv.loop2» =>
    have hi : i < m := by with_reducible assumption
    have L := ll_rep hinv pre₁ pre₂ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ (by vjl_lia) pre₁₀.sorted_sym hi r hr.symm h2 2 3 _ (Or.inl ⟨rfl, rfl, by vjl_lia, by vjl_lia, rfl⟩) _ rfl
    exact L.1 (by vjl_lia)
  case «inflate_lens!.loop1.inv.loop2.2» =>
    have hi : i < m := by with_reducible assumption
    have L := ll_rep hinv pre₁ pre₂ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ (by vjl_lia) pre₁₀.sorted_sym hi r hr.symm h2 3 3 _ (Or.inr (Or.inl ⟨rfl, rfl, by vjl_lia, rfl⟩)) _ rfl
    exact L.1 (by vjl_lia)
  case «inflate_lens!.loop1.inv.loop2.3» =>
    have hi : i < m := by with_reducible assumption
    have L := ll_rep hinv pre₁ pre₂ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ (by vjl_lia) pre₁₀.sorted_sym hi r hr.symm h2 7 11 _ (Or.inr (Or.inr ⟨rfl, rfl, by vjl_lia, by vjl_lia, by vjl_lia, rfl⟩)) _ rfl
    exact L.1 (by vjl_lia)
  case «inflate_lens!.loop1.post(_,i1,_,-1).2» =>
    have hi : i < m := by with_reducible assumption
    have L := ll_rep hinv pre₁ pre₂ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ (by vjl_lia) pre₁₀.sorted_sym hi r hr.symm h2 2 3 _ (Or.inl ⟨rfl, rfl, by vjl_lia, by vjl_lia, rfl⟩) _ rfl
    refine ⟨hinv.len, by simp, fun h => absurd h (by decide), fun _ => L.2 (by vjl_lia)⟩
  case «inflate_lens!.loop1.post(_,i1,_,-1).3» =>
    have hi : i < m := by with_reducible assumption
    have L := ll_rep hinv pre₁ pre₂ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ (by vjl_lia) pre₁₀.sorted_sym hi r hr.symm h2 3 3 _ (Or.inr (Or.inl ⟨rfl, rfl, by vjl_lia, rfl⟩)) _ rfl
    refine ⟨hinv.len, by simp, fun h => absurd h (by decide), fun _ => L.2 (by vjl_lia)⟩
  case «inflate_lens!.loop1.post(_,i1,_,-1).4» =>
    have hi : i < m := by with_reducible assumption
    have L := ll_rep hinv pre₁ pre₂ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ (by vjl_lia) pre₁₀.sorted_sym hi r hr.symm h2 7 11 _ (Or.inr (Or.inr ⟨rfl, rfl, by vjl_lia, by vjl_lia, by vjl_lia, rfl⟩)) _ rfl
    refine ⟨hinv.len, by simp, fun h => absurd h (by decide), fun _ => L.2 (by vjl_lia)⟩
  case «inflate_lens!.loop1.post(bb,ip,cnt,0)» =>
    have hi : ¬i < m := by with_reducible assumption
    obtain ⟨e1, e2, e3, e6, e4, e5⟩ := ll_exit hinv pre₇ hi
    exact ⟨e1, by simp, fun _ => ⟨e2, e3, e6, e4, e5⟩, fun h => absurd rfl h⟩
  case «inflate_lens!.loop2.inv.loop2» =>
    have hk : k < r := by with_reducible assumption
    exact rep_step hrep hk
  case «inflate_lens!.loop2.inv.loop1» =>
    have hk : ¬k < r := by with_reducible assumption
    exact rep_exit hrep hk
  all_goals try (
    have hlo := hinv.low
    have hhi := hinv.high
    have hml := hinv.m_le)
  all_goals try (
    have hlo := hrep.low
    have hfit := hrep.fit
    have hkh := hrep.k_hi
    have hkl := hrep.k_lo
    have hrp := hrep.r_pos
    have hml := hrep.m_le)
  all_goals try (have hc64 := inflate_refill_post₁.high)
  all_goals try (
    have q4 : ((b1.toNat / 2 ^ r.2.toNat % 2 ^ (2 : Int).toNat : Nat) : Int) < 4 := by
      have := Nat.mod_lt (b1.toNat / 2 ^ r.2.toNat) (show 2 ^ (2 : Int).toNat > 0 by positivity)
      have e : 2 ^ (2 : Int).toNat = 4 := rfl
      rw [e] at this; exact_mod_cast this
    have q8 : ((b1.toNat / 2 ^ r.2.toNat % 2 ^ (3 : Int).toNat : Nat) : Int) < 8 := by
      have := Nat.mod_lt (b1.toNat / 2 ^ r.2.toNat) (show 2 ^ (3 : Int).toNat > 0 by positivity)
      have e : 2 ^ (3 : Int).toNat = 8 := rfl
      rw [e] at this; exact_mod_cast this
    have q128 : ((b1.toNat / 2 ^ r.2.toNat % 2 ^ (7 : Int).toNat : Nat) : Int) < 128 := by
      have := Nat.mod_lt (b1.toNat / 2 ^ r.2.toNat) (show 2 ^ (7 : Int).toNat > 0 by positivity)
      have e : 2 ^ (7 : Int).toNat = 128 := rfl
      rw [e] at this; exact_mod_cast this
    have qb : (0 : Int) ≤ ((b1.toNat % 2 ^ (7 : Nat) : Nat) : Int) ∧ ((b1.toNat % 2 ^ (7 : Nat) : Nat) : Int) < 128 := by
      constructor
      · positivity
      · have := Nat.mod_lt b1.toNat (show 2 ^ 7 > 0 by positivity); exact_mod_cast this)
  all_goals first
    | exact i64_in (by vjl_lia) (by vjl_lia)
    | exact i64_in (by positivity) (by vjl_lia)
    | (constructor <;> lia)
    | (rw [pre₁₀.tab_len]; constructor <;> vjl_lia)
    | exact Ne.symm (by assumption)
    | (simp only [Measure.Lt, Measure.lt, Measure.maxLength, List.length]; refine ⟨by decide, ?_⟩; vjl_lia)
    | skip

end Inflate
