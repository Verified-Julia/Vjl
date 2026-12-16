import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem pd_same (C S : List Int) (t l : Nat) (m : Int) (hl : 1 ≤ l) (hm : 0 ≤ m)
    (hne : codeOf t l - fstC C l ≠ m) : partialDec C S t l (m + 1) = partialDec C S t l m := by
  rw [partialDec_step C S t l m hl hm, if_neg (by tauto)]

theorem tab_cast (tab : List Int) (t : Nat) (k : Int) (h : (t : Int) = k) : tab⟦(t : Int) + 1⟧ = tab⟦k + 1⟧ := by
  rw [h]

theorem fill_other (C S : List Int) (t l : Nat) (code m j : Int) (hl : 1 ≤ l) (hm : 0 ≤ m) (h0 : 0 ≤ code)
    (hc : code < 2 ^ l) (he : code = fstC C l + m) (hjm : j % 2 ^ l = codeOf code.toNat l) (h1 : j < t)
    (h2 : (t : Int) < j + 2 ^ l) : partialDec C S t l (m + 1) = partialDec C S t l m := by
  apply pd_same _ _ _ _ _ hl hm
  intro heq
  have ht := (fill_iff C t l code m h0 hc he).1 heq
  have hsub : ((t : Int) - j) % 2 ^ l = 0 := by
    rw [Int.sub_emod, ht, hjm, sub_self, Int.zero_emod]
  have : ((t : Int) - j) % 2 ^ l = t - j := Int.emod_eq_of_lt (by vjl_lia) (by vjl_lia)
  lia

set_option maxHeartbeats 400000 in
theorem inflate_table!.proof : inflate_table!.Obligations := by
  vjl_auto2
  vjl_at "inflate_table!.loop3" =>
    try (
      have hcl := pre₅ l (by vjl_lia) (by vjl_lia)
      have hsucc := startC_succ count l.toNat (by vjl_lia)
      rw [show ((l.toNat : Nat) : Int) = l by vjl_lia] at hsucc
      have hst := startC_le count pre₅ l.toNat 16 (by vjl_lia) le_rfl
      have hst1 := startC_le count pre₅ (l.toNat + 1) 16 (by vjl_lia) le_rfl
      have hf := fstC_bound count pre₅ l.toNat (by vjl_lia)
      have hpl : (2 : Int) ^ l.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
      have hpl1 : (1 : Int) ≤ 2 ^ l.toNat := one_le_pow₀ (by vjl_lia))
  vjl_at "inflate_table!.loop4" =>
    try (
      have hcl := pre₅ l (by vjl_lia) (by vjl_lia)
      have hsucc := startC_succ count l.toNat (by vjl_lia)
      rw [show ((l.toNat : Nat) : Int) = l by vjl_lia] at hsucc
      have hst := startC_le count pre₅ l.toNat 16 (by vjl_lia) le_rfl
      have hst1 := startC_le count pre₅ (l.toNat + 1) 16 (by vjl_lia) le_rfl
      have hf := fstC_bound count pre₅ l.toNat (by vjl_lia)
      have hpl : (2 : Int) ^ l.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
      have hpl1 : (1 : Int) ≤ 2 ^ l.toNat := one_le_pow₀ (by vjl_lia))
  vjl_at "inflate_table!.loop5" =>
    try (
      have hcl := pre₅ l (by vjl_lia) (by vjl_lia)
      have hst := startC_le count pre₅ l.toNat 16 (by vjl_lia) le_rfl
      have hf := fstC_bound count pre₅ l.toNat (by vjl_lia)
      have hpl : (2 : Int) ^ l.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
      have hpl1 : (1 : Int) ≤ 2 ^ l.toNat := one_le_pow₀ (by vjl_lia)
      have htb2 : (2 : Int) ^ tb.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia))
  case «inflate_table!.loop1.inv.loop1.zero» =>
    intro t h0 h1
    rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    split
    · rfl
    · exact zero t h0 (by vjl_lia)
  case «inflate_table!.loop1.inv.loop2.code_eq» => rfl
  case «inflate_table!.loop1.inv.loop2.idx_eq» => rfl
  case «inflate_table!.loop1.inv.loop2.tab_eq» =>
    intro t ht
    rw [zero t (by vjl_lia) (by vjl_lia), show Int.toNat 1 - 1 = 0 from rfl, idec, if_pos (by vjl_lia)]
    rfl
  case «inflate_table!.loop2.inv.loop3.c_low» => exact (pre₅ l (by vjl_lia) (by vjl_lia)).1
  case «inflate_table!.loop2.inv.loop3.tab_eq» =>
    intro t ht
    rw [tab_eq t ht, sub_self, partialDec_zero _ _ _ _ (by vjl_lia)]
  case «inflate_table!.loop2.post().2» =>
    intro t ht
    rw [tab_eq t (by vjl_lia), show l.toNat - 1 = tb.toNat by vjl_lia]
  case «inflate_table!.loop3.overflow.add(idx)» =>
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_table!.loop3.bounds.sorted[idx]» =>
    constructor <;> vjl_lia
  all_goals first
    | exact (idx_bound sorted pre₈ _).1
    | exact (idx_bound sorted pre₈ _).2
    | (unfold entryOf; split_ifs <;> first | (with_reducible assumption) | (exfalso; vjl_lia))
    | skip
  case «inflate_table!.loop3.inv.loop4.rev» => rfl
  case «inflate_table!.loop3.inv.loop4.2.rev» => rfl
  case «inflate_table!.loop3.inv.loop4.3.rev» => rfl
  case «inflate_table!.loop3.overflow.add(code)» =>
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_table!.loop3.overflow.add(idx).2» =>
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_table!.loop3.overflow.add(code).2» =>
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_table!.loop3.overflow.add(idx).3» =>
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_table!.loop3.overflow.add(code).3» =>
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_table!.loop3.overflow.add(idx).4» =>
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_table!.loop3.inv.loop3.tab_eq» =>
    have hsk : ¬code < IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.shl 1 (IntTy.u8.wrap l)) := by with_reducible assumption
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia)] at hsk
    intro t ht
    rw [tab_eq t ht, show count⟦l + 1⟧ - (c - 1) = (count⟦l + 1⟧ - c) + 1 by ring]
    rw [pd_same _ _ _ _ _ (by vjl_lia) (by vjl_lia)]
    have := codeOf_lt t l.toNat
    vjl_lia
  case «inflate_table!.loop3.inv.loop3.2.tab_eq» =>
    have hsk : ¬code < IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.shl 1 (IntTy.u8.wrap l)) := by with_reducible assumption
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia)] at hsk
    intro t ht
    rw [tab_eq t ht, show count⟦l + 1⟧ - (c - 1) = (count⟦l + 1⟧ - c) + 1 by ring]
    rw [pd_same _ _ _ _ _ (by vjl_lia) (by vjl_lia)]
    have := codeOf_lt t l.toNat
    vjl_lia
  case «inflate_table!.loop3.inv.loop3.3.tab_eq» =>
    have hsk : ¬code < IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.shl 1 (IntTy.u8.wrap l)) := by with_reducible assumption
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia)] at hsk
    intro t ht
    rw [tab_eq t ht, show count⟦l + 1⟧ - (c - 1) = (count⟦l + 1⟧ - c) + 1 by ring]
    rw [pd_same _ _ _ _ _ (by vjl_lia) (by vjl_lia)]
    have := codeOf_lt t l.toNat
    vjl_lia
  case «inflate_table!.loop3.inv.loop2.code_eq» =>
    rw [shl_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by norm_num; vjl_lia), show (l + 1).toNat = l.toNat + 1 by vjl_lia,
      fstC_succ _ _ (by vjl_lia), show ((l.toNat : Nat) : Int) = l by vjl_lia, code_eq]
    norm_num
    ring_nf
    vjl_lia
  case «inflate_table!.loop3.inv.loop2.idx_eq» =>
    rw [show (l + 1).toNat = l.toNat + 1 by vjl_lia, hsucc, idx_eq]
    ring_nf
    vjl_lia
  case «inflate_table!.loop3.inv.loop2.tab_eq» =>
    intro t ht
    rw [tab_eq t ht, show count⟦l + 1⟧ - c = count⟦((l.toNat : Nat) : Int) + 1⟧ by
      rw [show ((l.toNat : Nat) : Int) = l by vjl_lia]; vjl_lia, partialDec_full _ _ _ _ (by vjl_lia),
      show (l + 1).toNat - 1 = l.toNat by vjl_lia]
  case «inflate_table!.loop4.inv.loop4.rev» =>
    have hf := fstC_bound count pre₅ l.toNat (by vjl_lia)
    have hpl : (2 : Int) ^ l.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
    exact rev_step code r k (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) rev
  case «inflate_table!.loop4.inv.loop5.j_low» =>
    rw [rev]; exact codeOf_nonneg _ _
  case «inflate_table!.loop4.inv.loop5.j_mod» =>
    rw [rev, show k.toNat = l.toNat by vjl_lia]
    exact Int.emod_eq_of_lt (codeOf_nonneg _ _) (codeOf_lt _ _)
  case «inflate_table!.loop4.inv.loop5.tab_eq» =>
    intro t ht
    rw [tab_eq t ht]
    split
    next htr =>
      rw [pd_same _ _ _ _ _ (by vjl_lia) (by vjl_lia)]
      intro heq
      have := (fill_iff count t l.toNat code (count⟦l + 1⟧ - c) (by vjl_lia) code_fits (by vjl_lia)).1 heq
      rw [rev, show k.toNat = l.toNat by vjl_lia] at htr
      have hr := codeOf_lt code.toNat l.toNat
      rw [Int.emod_eq_of_lt (by vjl_lia) (by vjl_lia)] at this
      lia
    · rfl
  case «inflate_table!.loop5.inv.loop5.j_mod» =>
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia), Int.add_emod_right, j_mod]
  case «inflate_table!.loop5.inv.loop5.2.j_mod» =>
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia), Int.add_emod_right, j_mod]
  case «inflate_table!.loop5.inv.loop5.tab_eq» =>
    have hz : tab⟦j + 1⟧ = 0 := by with_reducible assumption
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia)]
    intro t ht
    have hlen : (tab.length : Int) = size := len
    rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    by_cases htj : (t : Int) = j
    · rw [if_pos (by vjl_lia), if_pos (by vjl_lia)]
      have h0 := tab_eq t ht
      rw [if_neg (by vjl_lia), tab_cast tab t j htj, hz] at h0
      have hv := partialDec_val count sorted pre₈ t l.toNat (count⟦l + 1⟧ - c) (by vjl_lia)
      have hzero := (tabE_zero_iff kind _ (by rcases hv with h | h; left; exact h; right; vjl_lia)).1 h0.symm
      rw [partialDec_step _ _ _ _ _ (by vjl_lia) (by vjl_lia), if_pos ⟨hzero,
        (fill_iff count t l.toNat code (count⟦l + 1⟧ - c) (by vjl_lia) code_fits (by vjl_lia)).2 (by rw [htj]; exact j_mod)⟩]
      have hfe : codeOf t l.toNat - fstC count l.toNat = count⟦l + 1⟧ - c :=
        (fill_iff count t l.toNat code (count⟦l + 1⟧ - c) (by vjl_lia) code_fits (by vjl_lia)).2 (by rw [htj]; exact j_mod)
      unfold tabE
      rw [if_neg (by vjl_lia), e_eq]
      unfold slotC
      rw [hfe, idx_eq, show ((l.toNat : Nat) : Int) = l by vjl_lia]
    · rw [if_neg (by vjl_lia), tab_eq t ht]
      by_cases h1 : (t : Int) < j
      · rw [if_pos h1, if_pos (by vjl_lia)]
      · rw [if_neg h1]
        by_cases h2 : (t : Int) < j + 2 ^ l.toNat
        · rw [if_pos h2, fill_other count sorted t l.toNat code (count⟦l + 1⟧ - c) j (by vjl_lia) (by vjl_lia) (by vjl_lia)
            code_fits (by vjl_lia) j_mod (by vjl_lia) h2]
        · rw [if_neg h2]
  case «inflate_table!.loop5.inv.loop5.2.tab_eq» =>
    have hnz : ¬tab⟦j + 1⟧ = 0 := by with_reducible assumption
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia)]
    intro t ht
    by_cases htj : (t : Int) = j
    · have h0 := tab_eq t ht
      rw [if_neg (by vjl_lia), tab_cast tab t j htj] at h0
      have hv := partialDec_val count sorted pre₈ t l.toNat (count⟦l + 1⟧ - c) (by vjl_lia)
      have hnz2 : (partialDec count sorted t l.toNat (count⟦l + 1⟧ - c)).2 ≠ 0 := by
        intro hz
        have := (tabE_zero_iff kind _ (by rcases hv with h | h; left; exact h; right; vjl_lia)).2 hz
        rw [h0] at hnz
        exact hnz this
      rw [tab_eq t ht, if_neg (by vjl_lia), if_pos (by vjl_lia), partialDec_step _ _ _ _ _ (by vjl_lia) (by vjl_lia),
        if_neg (by tauto)]
    · rw [tab_eq t ht]
      by_cases h1 : (t : Int) < j
      · rw [if_pos h1, if_pos (by vjl_lia)]
      · rw [if_neg h1]
        by_cases h2 : (t : Int) < j + 2 ^ l.toNat
        · rw [if_pos h2, fill_other count sorted t l.toNat code (count⟦l + 1⟧ - c) j (by vjl_lia) (by vjl_lia) (by vjl_lia)
            code_fits (by vjl_lia) j_mod (by vjl_lia) h2]
        · rw [if_neg h2]
  case «inflate_table!.loop5.inv.loop3.tab_eq» =>
    intro t ht
    rw [tab_eq t ht, if_pos (by vjl_lia)]
    ring_nf
  case «inflate_table!.loop5.overflow.add(idx)» =>
    exact i64_in (by vjl_lia) (by vjl_lia)

end Inflate
