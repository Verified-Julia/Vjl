import Inflate.FastSem

open Vjl Vjl.Logic

namespace Inflate

theorem dd_lt_at (dd : List Int) (h : ∀ k : Nat, (k : Int) < 256 → dd⟦(k : Int) + 1⟧ < 2 ^ 57) (q : Int) (h0 : 0 ≤ q)
    (h1 : q < 256) : dd⟦q + 1⟧ < 2 ^ 57 := by
  have := h q.toNat (by vjl_lia)
  rwa [show ((q.toNat : Nat) : Int) = q by vjl_lia] at this

theorem inflate_fval__inbounds.proof : inflate_fval__inbounds.Obligations := by
  vjl_auto2 keep
  all_goals
    have hddl := pre₆.dd_len
    have hddlt := pre₆.dd_lt
    have heel := pre₆.ee_len
    have hq0 : 0 ≤ i / 2 ^ x.toNat := Int.ediv_nonneg pre₁ (by positivity)
    have hq1 : i / 2 ^ x.toNat ≤ i := Int.ediv_le_self _ pre₁
    have K1 : IntTy.i64.wrap (BitOp.apply .i64 .and (IntTy.i64.wrap (BitOp.apply .i64 .ashr i (IntTy.u8.wrap x))) 255) =
        i / 2 ^ x.toNat % 256 := by
      rw [u8_wrap_of x pre₃ (by vjl_lia), ashr_i64 i x pre₁ (by vjl_lia) pre₃ (by vjl_lia),
        and_low_i64 _ hq0 (by vjl_lia) 8 (by norm_num) 255 (by norm_num)]
      norm_num
    have K2 : IntTy.i64.wrap (BitOp.apply .i64 .and i mask) = i % 2 ^ x.toNat :=
      and_low_i64 i pre₁ (by vjl_lia) x.toNat (by vjl_lia) mask pre₅
    have hk0 : 0 ≤ i / 2 ^ x.toNat % 256 := Int.emod_nonneg _ (by norm_num)
    have hk1 : i / 2 ^ x.toNat % 256 < 256 := Int.emod_lt_of_pos _ (by norm_num)
    have hdk := dd_lt_at dd hddlt _ hk0 hk1
    have hm0 : 0 ≤ i % 2 ^ x.toNat := Int.emod_nonneg _ (by positivity)
    have hm1 : i % 2 ^ x.toNat < 2 ^ x.toNat := Int.emod_lt_of_pos _ (by positivity)
    have hpx : (2 : Int) ^ x.toNat ≤ 2 ^ 31 := pow_le_pow_right₀ (by norm_num) (by vjl_lia)
    have hdv := inRange_idx dd_elems
      (show 1 ≤ i / 2 ^ x.toNat % 256 + 1 by vjl_lia) (show i / 2 ^ x.toNat % 256 + 1 ≤ dd.length by vjl_lia)
    simp only [Obl, K1, K2] at *
  all_goals try vjl_unwrap
  all_goals first
    | (constructor <;> vjl_lia)
    | (simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false,
         if_true]
       constructor <;> vjl_lia)
    | (have hdv := inRange_idx dd_elems (show 1 ≤ i / 2 ^ x.toNat % 256 + 1 by vjl_lia)
         (show i / 2 ^ x.toNat % 256 + 1 ≤ dd.length by vjl_lia)
       simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false,
         if_true] at hdv add_range ⊢
       constructor <;> vjl_lia)
    | (have h1 : islen = true := by with_reducible assumption
       have h2 : ee⟦i / 2 ^ x.toNat % 256 + 1⟧ ≤ lim := by with_reducible assumption
       rw [if_pos h1, if_pos h2])
    | (have h1 : islen = true := by with_reducible assumption
       have h2 : ¬ee⟦i / 2 ^ x.toNat % 256 + 1⟧ ≤ lim := by with_reducible assumption
       rw [if_pos h1, if_neg h2])
    | (have h1 : ¬islen = true := by
         first
           | with_reducible assumption
           | (intro h; have h3 : islen = false := by with_reducible assumption
              rw [h3] at h; exact absurd h (by decide))
       rw [if_neg h1])

end Inflate
