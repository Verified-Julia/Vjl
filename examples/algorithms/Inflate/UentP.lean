import Inflate.FastSem

open Vjl Vjl.Logic

namespace Inflate

theorem loop_refl (buf : List Int) (nin ip cnt op hdr bb : Int) (hn : 0 ≤ nin) (hop : nin + 1 ≤ op)
    (hopl : op ≤ buf.length + 1) (hip : ip ≤ nin + 64) (hw : Window (buf.take nin.toNat) bb ip cnt) :
    BlockLoop buf buf nin ip cnt op bb ip cnt op hdr buf.length :=
  ⟨rfl, rfl, rfl, hw, hip, hop, hopl, ⟨le_rfl, fun _ => same_refl _ _ _ _, fun h1 h2 => by vjl_lia⟩⟩

theorem uni_low (littab distab : List Int) (t e : Int) (he : e = fuseU littab distab t) (hu : e / 32768 % 2 = 0) :
    e % 64 = e % 32 := by
  subst he
  unfold fuseU at hu ⊢
  split_ifs at hu ⊢ with h1 h2 h3 h4
  · norm_num at hu
  · unfold fLit
    have := Int.emod_nonneg littab⟦t + 1⟧ (show (32 : Int) ≠ 0 by norm_num)
    have := Int.emod_lt_of_pos littab⟦t + 1⟧ (show (0 : Int) < 32 by norm_num)
    generalize littab⟦t + 1⟧ / 65536 % 256 = B at *
    generalize littab⟦t + 1⟧ % 32 = L at *
    vjl_lia
  · unfold fLD
    obtain ⟨_, _, _, h22⟩ := h4
    have := Int.emod_nonneg littab⟦t + 1⟧ (show (32 : Int) ≠ 0 by norm_num)
    have := Int.emod_nonneg (littab⟦t + 1⟧ / 1024) (show (32 : Int) ≠ 0 by norm_num)
    have := Int.emod_nonneg (fG distab littab⟦t + 1⟧ t) (show (32 : Int) ≠ 0 by norm_num)
    have := Int.emod_nonneg (fG distab littab⟦t + 1⟧ t / 1024) (show (32 : Int) ≠ 0 by norm_num)
    have hP0 : 0 ≤ littab⟦t + 1⟧ % 32 + littab⟦t + 1⟧ / 1024 % 32 + fG distab littab⟦t + 1⟧ t % 32 := by vjl_lia
    generalize littab⟦t + 1⟧ / 65536 + t / 2 ^ (littab⟦t + 1⟧ % 32).toNat % 2 ^ (littab⟦t + 1⟧ / 1024 % 32).toNat = Z at *
    generalize fG distab littab⟦t + 1⟧ t / 65536 = G at *
    generalize littab⟦t + 1⟧ % 32 + littab⟦t + 1⟧ / 1024 % 32 + fG distab littab⟦t + 1⟧ t % 32 = P at *
    generalize fG distab littab⟦t + 1⟧ t / 1024 % 32 = Y at *
    vjl_lia
  · unfold fLen at hu
    have := Int.emod_nonneg littab⟦t + 1⟧ (show (32 : Int) ≠ 0 by norm_num)
    have := Int.emod_lt_of_pos littab⟦t + 1⟧ (show (0 : Int) < 32 by norm_num)
    have := Int.emod_nonneg (littab⟦t + 1⟧ / 1024) (show (32 : Int) ≠ 0 by norm_num)
    have := Int.emod_lt_of_pos (littab⟦t + 1⟧ / 1024) (show (0 : Int) < 32 by norm_num)
    generalize littab⟦t + 1⟧ / 65536 = Q at *
    generalize littab⟦t + 1⟧ / 1024 % 32 = X at *
    generalize littab⟦t + 1⟧ % 32 = L at *
    lia
  · have := Int.emod_nonneg littab⟦t + 1⟧ (show (32 : Int) ≠ 0 by norm_num)
    have := Int.emod_lt_of_pos littab⟦t + 1⟧ (show (0 : Int) < 32 by norm_num)
    generalize littab⟦t + 1⟧ % 32 = L at *
    vjl_lia

set_option maxHeartbeats 400000 in
theorem inflate_uent!.proof : inflate_uent!.Obligations := by
  vjl_auto2 keep
  all_goals
    have he0 : 0 ≤ e0 ∧ e0 < 2 ^ 64 := u64_bounds e0_range
    have hb0 : 0 ≤ bb0 ∧ bb0 < 2 ^ 64 := u64_bounds bb0_range
    obtain ⟨U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15⟩ := u64_ent e0 he0.1 he0.2
    simp only [U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15] at *
    have hfb := uni_bounds pre₉ bb0.toNat e0 pre₁₁ pre₁₂
    have hA : IntTy.u64.wrap (BitOp.apply .u64 .and e0 63) = e0 % 32 := by
      rw [show (63 : Int) = 2 ^ 6 - 1 by norm_num, and_low_u64 _ he0.1 he0.2 6 (by norm_num)]
      norm_num
      exact uni_low _ _ _ _ pre₁₁ pre₁₂
    simp only [hA] at *
  all_goals try (
    obtain ⟨B1, B2⟩ := u64_bb bb0 (e0 % 32) (e0 / 256 % 64) hb0.1 hb0.2 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)
    simp only [B1, B2] at *)
  all_goals try (
    have S1 := shl1_u64 (e0 % 32) (by vjl_lia) (by vjl_lia)
    simp only [S1] at *)
  all_goals
    have hX : (bb0.toNat % 2 ^ (e0 % 32).toNat / 2 ^ (e0 / 256 % 64).toNat : Nat) < 2 ^ 32 := by
      have h1 := Nat.mod_lt bb0.toNat (show 0 < 2 ^ (e0 % 32).toNat by positivity)
      have h2 : 2 ^ (e0 % 32).toNat ≤ 2 ^ 32 := Nat.pow_le_pow_right (by norm_num) (by vjl_lia)
      have h3 := Nat.div_le_self (bb0.toNat % 2 ^ (e0 % 32).toNat) (2 ^ (e0 / 256 % 64).toNat)
      vjl_lia
    have hX' : ((bb0.toNat % 2 ^ (e0 % 32).toNat / 2 ^ (e0 / 256 % 64).toNat : Nat) : Int) < 2 ^ 32 := by
      exact_mod_cast hX
    have hP : (1 : Int) ≤ 2 ^ (e0 % 32).toNat ∧ (2 : Int) ^ (e0 % 32).toNat ≤ 2 ^ 32 :=
      ⟨one_le_pow₀ (by norm_num), pow_le_pow_right₀ (by norm_num) (by vjl_lia)⟩
  all_goals try (
    have hbn : (bb0.toNat : Int) < 2 ^ 64 := by vjl_lia
    have hn : bb0.toNat / 2 ^ (e0 % 32).toNat < 2 ^ 64 := lt_of_le_of_lt (Nat.div_le_self _ _) (by exact_mod_cast hbn)
    rw [u64_idx _ hn] at *)
  all_goals
    have hinv := loop_refl buf nin ip cnt0 op0 hdr bb0 pre₁ (by vjl_lia) (by vjl_lia) pre₅ pre₈
    have hdl : (bb0.toNat % 2 ^ (e0 % 32).toNat / 2 ^ (e0 / 256 % 64).toNat : Nat) = 0 ∨
        (1 ≤ e0 / 1099511627776) := Or.inr hfb.2.2.2.2.2.1
  case «inflate_uent!.entry.post(_,_,_,_,-1)» =>
    simp only [Obl]
    have hchk : op0 + e0 / 16777216 % 2 - nin - 1 <
        e0 / 1099511627776 + ((bb0.toNat % 2 ^ (e0 % 32).toNat / 2 ^ (e0 / 256 % 64).toNat : Nat) : Int) := by
      with_reducible assumption
    refine ⟨Or.inr trivial, fun h => absurd h (by decide),
      fun _ => ⟨by rw [length_iset], take_iset_of_lt _ _ _ _ (by vjl_lia), ?_⟩⟩
    rw [length_iset]
    exact uni_fail pre₉ hinv pre₁ (by have := length_take_toNat buf nin pre₁ (by vjl_lia); vjl_lia) pre₆ pre₇ pre₂ e0 pre₁₁ pre₁₂ hchk
  case «inflate_uent!.entry.post(_,_,_,_,0)» =>
    simp only [Obl]
    have hchk : ¬op0 + e0 / 16777216 % 2 - nin - 1 <
        e0 / 1099511627776 + ((bb0.toNat % 2 ^ (e0 % 32).toNat / 2 ^ (e0 / 256 % 64).toNat : Nat) : Int) := by
      with_reducible assumption
    obtain ⟨M, m1, m2, m3, m4, m5, m6⟩ := uni_entry pre₉ hinv pre₁ (by vjl_lia) pre₆ pre₇ pre₂ (by vjl_lia) e0 pre₁₁ pre₁₂ buf'
      inflate_copy_u__inbounds!_post₁ hchk inflate_copy_u__inbounds!_post₂
    refine ⟨Or.inl trivial, fun _ => ⟨M, by vjl_lia, by vjl_lia, by vjl_lia, by vjl_lia, by simp only [Int.toNat_natCast]⟩,
      fun h => absurd h (by decide)⟩
  case «inflate_uent!.entry.pre.inflate_copy_u__inbounds!» =>
    simp only [Obl, length_iset]
    refine ⟨by vjl_lia, by vjl_lia, by vjl_lia, by vjl_lia, pre₄⟩
  all_goals try (
    simp only [Obl]
    first
      | vjl_lia
      | (constructor <;> vjl_lia)
      | (rw [length_iset]; vjl_lia)
      | (simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false,
           if_true]
         constructor <;> vjl_lia))

end Inflate
