import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem inflate_slow__inbounds.proof : inflate_slow__inbounds.Obligations := by
  vjl_auto2
  case «inflate_slow__inbounds.entry.inv.loop1.code_eq» => rfl
  case «inflate_slow__inbounds.entry.inv.loop1.first_eq» => rfl
  case «inflate_slow__inbounds.entry.inv.loop1.idx_eq» => rfl
  all_goals
    have hB := u64_bounds bb_range
  all_goals first
    | (have hl15 : l ≤ 15 := by with_reducible assumption
       have hX := slow_code bb code l hB.1 hB.2 low hl15 code_eq
       simp only [hX] at *
       have hcl := codeOf_lt bb.toNat l.toNat
       have hpow : (2 : Int) ^ l.toNat ≤ 2 ^ 15 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
       have hcn := codeOf_nonneg bb.toNat l.toNat
       have hf := fstC_bound count pre₂ l.toNat (by vjl_lia)
       have hst := startC_le count pre₂ l.toNat 16 (by vjl_lia) le_rfl
       have hst1 := startC_le count pre₂ (l.toNat + 1) 16 (by vjl_lia) le_rfl
       have hsucc := startC_succ count l.toNat (by vjl_lia)
       have hcl1 := pre₂ l (by vjl_lia) (by vjl_lia)
       rw [show ((l.toNat : Nat) : Int) = l by vjl_lia] at hsucc
       have hnn := nohit_nonneg count bb.toNat l.toNat (by vjl_lia) (fun k h1 h2 => none k h1 (by vjl_lia))
       first
         | exact i64_in (by vjl_lia) (by vjl_lia)
         | (constructor <;> vjl_lia)
         | (rw [idec_skip count sorted bb.toNat 1 l.toNat 15 (by vjl_lia) (by vjl_lia) (fun k h1 h2 => none k h1 (by vjl_lia)),
              idec, if_neg (by vjl_lia), if_pos ⟨by vjl_lia, by rw [show ((l.toNat : Nat) : Int) = l by vjl_lia]; vjl_lia⟩]
            unfold slotC
            rw [← first_eq, ← idx_eq, show ((l.toNat : Nat) : Int) = l by vjl_lia]
            ring_nf
            first | trivial | simp [Obl])
         | (rw [shl_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by norm_num; vjl_lia), show (l + 1).toNat - 1 = l.toNat by vjl_lia]
            norm_num; ring)
         | (rw [shl_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by norm_num; vjl_lia), show (l + 1).toNat = l.toNat + 1 by vjl_lia,
              fstC_succ _ _ (by vjl_lia), show ((l.toNat : Nat) : Int) = l by vjl_lia]
            norm_num; rw [first_eq]; ring)
         | (rw [show (l + 1).toNat = l.toNat + 1 by vjl_lia, hsucc, idx_eq])
         | (intro k h1 h2
            by_cases hk : (k : Int) = l
            · intro hh
              unfold HitC at hh
              rw [show k = l.toNat by vjl_lia] at hh
              lia
            · exact none k h1 (by vjl_lia)))
    | (have h16 : l = 16 := by vjl_lia
       rw [idec_skip count sorted bb.toNat 1 16 15 (by vjl_lia) (by vjl_lia) (fun k h1 h2 => none k h1 (by vjl_lia)), idec,
         if_pos (by vjl_lia)])

end Inflate
