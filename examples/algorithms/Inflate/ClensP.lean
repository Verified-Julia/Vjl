import Inflate.Program
import Inflate.DynSteps

open Vjl Vjl.Logic

namespace Inflate

theorem inflate_clens!.proof : inflate_clens!.Obligations := by
  vjl_auto2 keep
  all_goals
    try (rename ClLoop _ _ _ _ _ _ _ _ _ _ => hinv)
    try (rename ClZero _ _ => hz)
    try dsimp only at *
  case «inflate_clens!.loop1.inv.loop1» =>
    obtain ⟨hl, hlo, hhi, hzero⟩ := hz
    refine ⟨by rw [length_iset]; exact hl, by vjl_lia, by vjl_lia, fun k k0 k1 => ?_⟩
    rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    split
    · rfl
    · exact hzero k k0 (by vjl_lia)
  case «inflate_clens!.loop1.inv.loop2» =>
    obtain ⟨hl, hlo, hhi, hzero⟩ := hz
    subst bb_def ip_def cnt_def
    refine ⟨hl, le_rfl, by vjl_lia, pre₅, by ring, by vjl_lia, fun k k0 k1 => ?_, fun k k0 k1 => ?_⟩
    · rw [hzero k k0 (by vjl_lia)]; rfl
    · rw [show k = (k - 1) + 1 by ring, hzero (k - 1) (by vjl_lia) (by vjl_lia)]; vjl_lia
  case «inflate_clens!.loop2.post(bb,ip,cnt)» =>
    obtain ⟨hl, hlo, hhi, hw, hp, hipb, hvals, hsmall⟩ := hinv
    have hjn : j = ncode := by vjl_lia
    subst hjn
    exact ⟨hl, hw, hp, by vjl_lia, hvals, hsmall⟩
  all_goals try (
    have hj : j < ncode := by with_reducible assumption
    have hj0 := hinv.low
    have hc64 := inflate_refill_post₁.high
    have hb := window_range inflate_refill_post₁)
  all_goals first
    | exact i64_in (by vjl_lia) (by vjl_lia)
    | (constructor <;> vjl_lia)
    | (rw [ashr_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]; exact i64_in (by vjl_lia) (by vjl_lia))
    | (rw [ashr_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia), hinv.len]; constructor <;> vjl_lia)
    | (rw [cl_and7 _ hb.1 hb.2]; exact i64_in (by vjl_lia) (by have := Nat.mod_lt b1.toNat (show 8 > 0 by vjl_lia); vjl_lia))
    | (rw [hinv.len]; constructor <;> vjl_lia)
    | (simp only [Measure.Lt, Measure.lt, Measure.maxLength, List.length]; refine ⟨by decide, ?_⟩; vjl_lia)
    | (refine clens_inv2 hinv hj pre₈ inflate_refill_post₁ inflate_refill_post₃ inflate_refill_post₂ inflate_refill_post₄ ?_ (cl_and7 _ hb.1 hb.2) (lshr_u64 _ _ hb.1 hb.2 (by vjl_lia) (by vjl_lia))
       first
         | (subst_vars; rfl)
         | (rw [ordK_even j (by vjl_lia) (by vjl_lia) (by assumption), ashr_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]; rfl)
         | (rw [ordK_odd j (by vjl_lia) (by vjl_lia) (by assumption), ashr_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]; rfl))
    | skip

end Inflate
