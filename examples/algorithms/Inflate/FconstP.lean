import Inflate.FastSem

open Vjl Vjl.Logic

namespace Inflate

theorem inflate_fconst__inbounds.proof : inflate_fconst__inbounds.Obligations := by
  vjl_auto2
  all_goals
    have hb : 0 ≤ e ∧ e < 2 ^ 32 := by
      simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false] at e_range
      constructor <;> vjl_lia
    obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8⟩ := u32_ops e hb.1 hb.2
    have hx0 : 0 ≤ e / 1024 % 32 := Int.emod_nonneg _ (by norm_num)
    have hx1 : e / 1024 % 32 < 32 := Int.emod_lt_of_pos _ (by norm_num)
    have hq0 : 0 ≤ e / 65536 := Int.ediv_nonneg hb.1 (by norm_num)
    have hq1 : e / 65536 < 65536 := by vjl_lia
    have hr0 : 0 ≤ e / 65536 % 256 := Int.emod_nonneg _ (by norm_num)
    have hr1 : e / 65536 % 256 < 256 := Int.emod_lt_of_pos _ (by norm_num)
    simp only [Obl, E1, E2, E3, E4, E5, E6, E7, E8] at *
  all_goals try vjl_unwrap
  all_goals first
    | (simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false,
        if_true]
       constructor <;> vjl_lia)
    | rfl
    | (unfold fLen; rw [pre₃] <;> ring)
    | (have hc : e / 256 % 256 = 0 := by with_reducible assumption
       rw [if_pos hc]; unfold fLit; rw [pre₃] <;> ring)
    | (have hc : ¬e / 256 % 256 = 0 := by with_reducible assumption
       rw [if_neg hc, pre₃])
    | (have hp : (2 : Int) ^ (e / 1024 % 32).toNat ≤ 2 ^ 31 := pow_le_pow_right₀ (by norm_num) (by vjl_lia)
       have hp1 : (1 : Int) ≤ 2 ^ (e / 1024 % 32).toNat := one_le_pow₀ (by norm_num)
       try rw [u8_wrap_of _ hx0 (by vjl_lia)]
       rw [shl_i64 1 _ hx0 (by vjl_lia) (by norm_num) (by vjl_lia), one_mul]
       try (simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false,
         if_true]
            constructor <;> vjl_lia))

end Inflate
