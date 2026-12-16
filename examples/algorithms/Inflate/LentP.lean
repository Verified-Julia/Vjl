import Inflate.UentP

open Vjl Vjl.Logic

namespace Inflate

set_option maxHeartbeats 400000 in
theorem inflate_lent!.proof : inflate_lent!.Obligations := by
  vjl_auto2 keep
  all_goals
    have he0 : 0 ≤ e0 ∧ e0 < 2 ^ 64 := u64_bounds e0_range
    have hb0 : 0 ≤ bb0 ∧ bb0 < 2 ^ 64 := u64_bounds bb0_range
    have hDl : (distab.length : Int) = 256 := by rw [pre₉.dist.tab_len]; norm_num
    obtain ⟨U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15⟩ := u64_ent e0 he0.1 he0.2
    obtain ⟨N1, N2, N3, N4, N5, N6, N7, N8⟩ := lent_norm1 e0 bb0 he0.1 hb0.1 hb0.2
    obtain ⟨hd0, hd1⟩ := lent_d distab distab_elems hDl (bb0.toNat / 2 ^ (e0 % 32 + e0 / 65536 % 32).toNat)
    obtain ⟨D1, D2, D3, D4, D5, D6, D7, D8⟩ := u32_ops _ hd0 hd1
    obtain ⟨M1, M2, M3, M4, M5, M6, M7, M8⟩ :=
      lent_norm2 e0 bb0 distab⟦((bb0.toNat / 2 ^ (e0 % 32 + e0 / 65536 % 32).toNat % 256 : Nat) : Int) + 1⟧ hb0.1 hb0.2
    simp only [U1, U2, U3, U4, U5, U6, U7, U8, U9, U10, U11, U12, U13, U14, U15, N1, N2, N3, N4, N5, N6, N7, N8,
      D1, D2, D3, D4, D5, D6, D7, D8, M1, M2, M3, M4, M5, M6, M7, M8] at *
    generalize hDd : distab⟦((bb0.toNat / 2 ^ (e0 % 32 + e0 / 65536 % 32).toNat % 256 : Nat) : Int) + 1⟧ = d at *
  all_goals
    obtain ⟨R1, R2, R3, R4⟩ := lent_rng bb0.toNat e0 d
    have hL := fuse_len _ _ _ _ _ _ _ _ pre₉ bb0.toNat (by rw [← pre₁₁]; exact pre₁₂) (by rw [← pre₁₁]; exact pre₁₃)
    rw [← pre₁₁] at hL
    have hinv := loop_refl buf nin ip cnt0 op0 hdr bb0 pre₁ (by vjl_lia) (by vjl_lia) pre₅ pre₈
  case «inflate_lent!.entry.post(_,_,op0,_,-1)» =>
    simp only [Obl]
    have hm : ¬d % 32 = 0 := by with_reducible assumption
    have hv : ¬d / 256 % 4 = 3 := by with_reducible assumption
    have hD := len_dist _ _ _ _ _ _ _ _ pre₉ bb0.toNat e0 hL d hDd.symm hm hv
    obtain ⟨hc3, ht⟩ := lent_sizes hL hD
    simp only [hc3, ht] at *
    have hchk : op0 - nin - 1 < d / 65536 +
        ((bb0.toNat / 2 ^ (e0 % 32 + e0 / 65536 % 32 + d % 32).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int) := by
      with_reducible assumption
    exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide),
      fun _ => ⟨trivial, trivial, len_fail pre₉ hinv pre₁ (by vjl_lia) pre₆ pre₇ e0 hL d hD hchk⟩⟩
  case «inflate_lent!.entry.post(_,_,_,_,0)» =>
    simp only [Obl]
    have hm : ¬d % 32 = 0 := by with_reducible assumption
    have hv : ¬d / 256 % 4 = 3 := by with_reducible assumption
    have hD := len_dist _ _ _ _ _ _ _ _ pre₉ bb0.toNat e0 hL d hDd.symm hm hv
    obtain ⟨hc3, ht⟩ := lent_sizes hL hD
    simp only [hc3, ht] at *
    have hchk : ¬op0 - nin - 1 < d / 65536 +
        ((bb0.toNat / 2 ^ (e0 % 32 + e0 / 65536 % 32 + d % 32).toNat % 2 ^ (d / 1024 % 32).toNat : Nat) : Int) := by
      with_reducible assumption
    obtain ⟨M, m1, m2, m3, m4⟩ := len_entry pre₉ hinv pre₁ (by vjl_lia) pre₆ pre₇ (by vjl_lia) e0 hL d hD hchk buf'
      inflate_copy_u__inbounds!_post₁ inflate_copy_u__inbounds!_post₂
    exact ⟨Or.inl trivial, fun h => absurd h (by decide),
      fun _ => ⟨M, by vjl_lia, by vjl_lia, by vjl_lia, by vjl_lia, by simp only [Int.toNat_natCast]⟩, fun h => absurd h (by decide)⟩
  case «inflate_lent!.entry.pre.inflate_copy_u__inbounds!» =>
    simp only [Obl]
    have hm : ¬d % 32 = 0 := by with_reducible assumption
    have hv : ¬d / 256 % 4 = 3 := by with_reducible assumption
    have hD := len_dist _ _ _ _ _ _ _ _ pre₉ bb0.toNat e0 hL d hDd.symm hm hv
    obtain ⟨hc3, ht⟩ := lent_sizes hL hD
    simp only [hc3, ht] at *
    obtain ⟨v1, v2, v3⟩ := lent_vals hL hD
    exact ⟨v1, by vjl_lia, by vjl_lia, by vjl_lia, pre₄⟩
  all_goals try (
    simp only [Obl]
    first
      | vjl_lia
      | (constructor <;> vjl_lia)
      | (simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false,
           if_true]
         constructor <;> vjl_lia))

end Inflate
