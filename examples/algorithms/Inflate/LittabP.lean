import Inflate.FastSem
import Inflate.TableP

open Vjl Vjl.Logic

namespace Inflate

theorem lit_fields (s l : Int) (hs0 : 0 ≤ s) (hs : s < 320) (hl1 : 1 ≤ l) (hl : l ≤ 15) :
    0 ≤ entryOf 0 s l ∧ entryOf 0 s l < 2 ^ 32 ∧ entryOf 0 s l % 32 = l := by
  have h := tabE0_fields (s, l) (Or.inr ⟨hs0, hs, hl1, hl⟩)
  have he : tabE 0 (s, l) = entryOf 0 s l := by unfold tabE; rw [if_neg (by simp only; vjl_lia)]
  rw [he] at h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

theorem mirror_zeroD (tab fast dd ee : List Int) (n : Int) (hn : 2048 ≤ n)
    (hz : ∀ t, 0 ≤ t → t < n → tab⟦t + 1⟧ = 0) (hf : ∀ t, 0 ≤ t → t < n → fast⟦t + 1⟧ = 32768) :
    ∀ t : Nat, (t : Int) < 2048 → fast⟦(t : Int) + 1⟧ = fuseD tab dd ee t := by
  intro t ht
  rw [hf t (by vjl_lia) (by vjl_lia), fuseD, hz t (by vjl_lia) (by vjl_lia), fuseF, if_pos (by norm_num)]

theorem mirror_writeD (tab fast dd ee : List Int) (j e v : Int) (hj0 : 0 ≤ j) (hj : j < 2048)
    (htl : j + 1 ≤ tab.length) (hfl : (fast.length : Int) = 2048)
    (fmir : ∀ t : Nat, (t : Int) < 2048 → fast⟦(t : Int) + 1⟧ = fuseD tab dd ee t)
    (hv : v = fuseF e dd ee j) :
    ∀ t : Nat, (t : Int) < 2048 → (fast⟦j + 1 ↦ v⟧)⟦(t : Int) + 1⟧ = fuseD (tab⟦j + 1 ↦ e⟧) dd ee t := by
  intro t ht
  unfold fuseD
  rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia), idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
  by_cases h : (t : Int) + 1 = j + 1
  · rw [if_pos h, if_pos h, hv, show (t : Int) = j by vjl_lia]
  · rw [if_neg h, if_neg h, fmir t ht, fuseD]

theorem div_slot (j r i p : Int) (hp : 0 < p) (hr0 : 0 ≤ r) (hr : r < p) (hj : j = r + i * p) : j / p = i := by
  rw [hj, Int.add_mul_ediv_right _ _ (by vjl_lia), Int.ediv_eq_zero_of_lt hr0 hr, zero_add]

theorem fval_fuse (e : Int) (dd ee : List Int) (j i l : Int) (cf lenf lim add v : Int) (islen : Bool)
    (hl : e % 32 = l) (hl1 : 1 ≤ l) (hj : j / 2 ^ l.toNat = i)
    (hisl : islen = decide (e / 256 % 4 = 1))
    (hcf : cf = if e / 256 % 256 = 0 then fLit e else e % 32 + 32768) (hlenf : lenf = fLen e)
    (hlim : lim = 11 - l - e / 1024 % 32) (hadd : add = e / 65536 * 33554432 + (l + e / 1024 % 32) * 257)
    (hv : v = if islen = true then
      (if ee⟦i / 2 ^ (e / 1024 % 32).toNat % 256 + 1⟧ ≤ lim then
        dd⟦i / 2 ^ (e / 1024 % 32).toNat % 256 + 1⟧ + add + i % 2 ^ (e / 1024 % 32).toNat * 33554432
       else lenf) else cf) :
    v = fuseF e dd ee j := by
  subst hv hisl hcf hlenf hlim hadd
  unfold fuseF
  rw [if_neg (show ¬e % 32 = 0 by vjl_lia), hl, hj]
  by_cases h1 : e / 256 % 4 = 1
  · rw [if_pos h1, decide_eq_true h1, if_pos rfl]
  · rw [if_neg h1, decide_eq_false h1]
    simp only [Bool.false_eq_true, if_false]

set_option hygiene false in
macro "lt_pre" : tactic => `(tactic| (
    have hl1 : 1 ≤ l := by with_reducible assumption
    have hcl := hC l (by vjl_lia) (by vjl_lia)
    have hsucc := startC_succ count l.toNat (by vjl_lia)
    rw [show ((l.toNat : Nat) : Int) = l by vjl_lia] at hsucc
    have hst := startC_le count hC l.toNat 16 (by vjl_lia) le_rfl
    have hst1 := startC_le count hC (l.toNat + 1) 16 (by vjl_lia) le_rfl
    have hf := fstC_bound count hC l.toNat (by vjl_lia)
    have hpl : (2 : Int) ^ l.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
    have hpl1 : (1 : Int) ≤ 2 ^ l.toNat := one_le_pow₀ (by vjl_lia)))

set_option hygiene false in
macro "lt_pre5" : tactic => `(tactic| (
    have hl1 : 1 ≤ l := by with_reducible assumption
    have hcl := hC l (by vjl_lia) (by vjl_lia)
    have hst := startC_le count hC l.toNat 16 (by vjl_lia) le_rfl
    have hf := fstC_bound count hC l.toNat (by vjl_lia)
    have hpl : (2 : Int) ^ l.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
    have hpl1 : (1 : Int) ≤ 2 ^ l.toNat := one_le_pow₀ (by vjl_lia)
    have htb2 : (2 : Int) ^ tb.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)))

set_option hygiene false in
macro "lt_ent" : tactic => `(tactic| (
    have hk0 : kind = 0 := by with_reducible assumption
    have he_eq : e = entryOf kind sorted⟦idx + 1⟧ l := by with_reducible assumption
    have hsb := idx_bound sorted hsym (idx + 1)
    have hlo : 1 ≤ l := by with_reducible assumption
    have hhi : l ≤ tb := by with_reducible assumption
    have hlf0 := lit_fields sorted⟦idx + 1⟧ l hsb.1 hsb.2 hlo (by vjl_lia)
    have hlf : 0 ≤ e ∧ e < 2 ^ 32 ∧ e % 32 = l := by rw [he_eq, hk0]; exact hlf0
    obtain ⟨E1, E2, E3, E4, E5, E6, E7, E8⟩ := u32_ops e hlf.1 hlf.2.1
    have hx0 : 0 ≤ e / 1024 % 32 := Int.emod_nonneg _ (by norm_num)
    have hx1 : e / 1024 % 32 < 32 := Int.emod_lt_of_pos _ (by norm_num)
    have hq0 : 0 ≤ e / 65536 := Int.ediv_nonneg hlf.1 (by norm_num)
    have hq1 : e / 65536 < 65536 := by have := hlf.2.1; vjl_lia
    have hr0 : 0 ≤ e / 65536 % 256 := Int.emod_nonneg _ (by norm_num)
    have hr1 : e / 65536 % 256 < 256 := Int.emod_lt_of_pos _ (by norm_num)
    simp only [E1, E2, E3, E4, E5, E6, E7, E8] at *))

set_option maxHeartbeats 800000 in
theorem inflate_littab!.proof : inflate_littab!.Obligations := by
  vjl_auto2
  all_goals
    have hC : ∀ l : Int, 0 ≤ l → l ≤ 15 → 0 ≤ count⟦l + 1⟧ ∧ count⟦l + 1⟧ ≤ 320 := by with_reducible assumption
    have hsym : ∀ x ∈ sorted, 0 ≤ x ∧ x < 320 := by with_reducible assumption
    have htb : tb ≤ 11 := le_of_eq pre₂
  case «inflate_littab!.loop1.bounds.fast[j]» =>
    have hjs : j < size := by with_reducible assumption
    rw [size_eq, pre₂] at hjs
    constructor <;> vjl_lia
  case «inflate_littab!.loop1.inv.loop1.base.zero» =>
    intro t h0 h1
    rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    split
    · rfl
    · exact zero t h0 (by vjl_lia)
  case «inflate_littab!.loop1.inv.loop1.fzero» =>
    have hjs : j < size := by with_reducible assumption
    rw [size_eq, pre₂] at hjs
    intro t h0 h1
    rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    split
    · rfl
    · exact fzero t h0 (by vjl_lia)
  case «inflate_littab!.loop1.inv.loop2.base.code_eq» => rfl
  case «inflate_littab!.loop1.inv.loop2.base.idx_eq» => rfl
  case «inflate_littab!.loop1.inv.loop2.base.tab_eq» =>
    intro t ht
    rw [zero t (by vjl_lia) (by vjl_lia), show Int.toNat 1 - 1 = 0 from rfl, idec, if_pos (by vjl_lia)]
    rfl
  case «inflate_littab!.loop1.inv.loop2.fmir» =>
    rw [pre₂] at size_eq
    exact mirror_zeroD tab fast dd ee j (by norm_num at size_eq; vjl_lia) zero fzero
  case «inflate_littab!.loop2.inv.loop3.base.c_low» => exact (hC l (by vjl_lia) (by vjl_lia)).1
  case «inflate_littab!.loop2.inv.loop3.base.tab_eq» =>
    intro t ht
    rw [tab_eq t ht, sub_self, partialDec_zero _ _ _ _ (by vjl_lia)]
  case «inflate_littab!.loop2.post().3» =>
    intro t ht
    rw [tab_eq t (by vjl_lia), show l.toNat - 1 = tb.toNat by vjl_lia]
  case «inflate_littab!.loop2.post().4» =>
    intro t ht
    exact fmir t (by vjl_lia)
  case «inflate_littab!.loop3.overflow.add(idx)» =>
    lt_pre
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_littab!.loop3.bounds.sorted[idx]» =>
    lt_pre
    constructor <;> vjl_lia
  all_goals first
    | exact (idx_bound sorted hsym _).1
    | exact (idx_bound sorted hsym _).2
    | (unfold entryOf; split_ifs <;> first | (exact inflate_lit_entry__inbounds_post) | (exfalso; vjl_lia))
    | skip
  case «inflate_littab!.loop3.inv.loop4.base.rev» => rfl
  case «inflate_littab!.loop3.overflow.add(code)» =>
    lt_pre
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_littab!.loop3.overflow.add(idx).2» =>
    lt_pre
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_littab!.loop3.inv.loop3.base.tab_eq» =>
    lt_pre
    have hsk : ¬code < IntTy.i64.wrap (BitOp.apply IntTy.i64 BitOp.shl 1 (IntTy.u8.wrap l)) := by with_reducible assumption
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia)] at hsk
    intro t ht
    rw [tab_eq t ht, show count⟦l + 1⟧ - (c - 1) = (count⟦l + 1⟧ - c) + 1 by ring]
    rw [pd_same _ _ _ _ _ (by vjl_lia) (by vjl_lia)]
    have := codeOf_lt t l.toNat
    vjl_lia
  case «inflate_littab!.loop3.inv.loop2.base.code_eq» =>
    lt_pre
    rw [shl_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by norm_num; vjl_lia), show (l + 1).toNat = l.toNat + 1 by vjl_lia,
      fstC_succ _ _ (by vjl_lia), show ((l.toNat : Nat) : Int) = l by vjl_lia, code_eq]
    norm_num
    ring_nf
    vjl_lia
  case «inflate_littab!.loop3.inv.loop2.base.idx_eq» =>
    lt_pre
    rw [show (l + 1).toNat = l.toNat + 1 by vjl_lia, hsucc, idx_eq]
    ring_nf
    vjl_lia
  case «inflate_littab!.loop3.inv.loop2.base.tab_eq» =>
    lt_pre
    intro t ht
    rw [tab_eq t ht, show count⟦l + 1⟧ - c = count⟦((l.toNat : Nat) : Int) + 1⟧ by
      rw [show ((l.toNat : Nat) : Int) = l by vjl_lia]; vjl_lia, partialDec_full _ _ _ _ (by vjl_lia),
      show (l + 1).toNat - 1 = l.toNat by vjl_lia]
  case «inflate_littab!.loop4.inv.loop4.base.rev» =>
    have hl1 : 1 ≤ l := by with_reducible assumption
    have hf := fstC_bound count hC l.toNat (by vjl_lia)
    have hpl : (2 : Int) ^ l.toNat ≤ 2 ^ 11 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
    exact rev_step code r k (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) rev
  case «inflate_littab!.loop4.inv.loop5.base.j_low» =>
    rw [rev]; exact codeOf_nonneg _ _
  case «inflate_littab!.loop4.inv.loop5.base.j_mod» =>
    rw [rev, show k.toNat = l.toNat by vjl_lia]
    exact Int.emod_eq_of_lt (codeOf_nonneg _ _) (codeOf_lt _ _)
  case «inflate_littab!.loop4.inv.loop5.i_eq» =>
    rw [rev, show k.toNat = l.toNat by vjl_lia]; ring
  case «inflate_littab!.loop4.inv.loop5.base.tab_eq» =>
    lt_pre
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

  case «inflate_littab!.loop4.pre.inflate_fconst__inbounds.3» =>
    have hk0 : kind = 0 := by with_reducible assumption
    have hsb := idx_bound sorted hsym (idx + 1)
    have hl1 : 1 ≤ l := by with_reducible assumption
    have hhi : l ≤ tb := by with_reducible assumption
    have hlf0 := lit_fields sorted⟦idx + 1⟧ l hsb.1 hsb.2 hl1 (by vjl_lia)
    try simp only [Obl]
    rw [e_eq, hk0]; exact hlf0.2.2
  case «inflate_littab!.loop4.inv.loop5.el» =>
    have hk0 : kind = 0 := by with_reducible assumption
    have hsb := idx_bound sorted hsym (idx + 1)
    have hl1 : 1 ≤ l := by with_reducible assumption
    have hhi : l ≤ tb := by with_reducible assumption
    have hlf0 := lit_fields sorted⟦idx + 1⟧ l hsb.1 hsb.2 hl1 (by vjl_lia)
    try simp only [Obl]
    rw [e_eq, hk0]; exact hlf0.2.2
  case «inflate_littab!.loop5.pre.inflate_fval__inbounds.2» =>
    lt_pre5
    have hjs : j < size := by with_reducible assumption
    rw [size_eq, pre₂] at hjs
    norm_num at hjs
    have hil : i * 1 ≤ i * 2 ^ l.toNat := mul_le_mul_of_nonneg_left hpl1 i_low
    have := codeOf_nonneg code.toNat l.toNat
    try simp only [Obl]
    vjl_lia
  case «inflate_littab!.loop5.pre.inflate_fval__inbounds.5» =>
    try simp only [Obl]
    rw [inflate_fconst__inbounds_post₇, inflate_fconst__inbounds_post₁]
  case «inflate_littab!.loop5.inv.loop5.fmir» =>
    lt_pre5
    have hjs : j < size := by with_reducible assumption
    rw [size_eq, pre₂] at hjs
    norm_num at hjs
    have hcl0 := codeOf_nonneg code.toNat l.toNat
    have hcl1 := codeOf_lt code.toNat l.toNat
    have hj2 : j / 2 ^ l.toNat = i := div_slot j _ i _ (by positivity) hcl0 hcl1 i_eq
    have hpost := inflate_fval__inbounds_post
    rw [inflate_fconst__inbounds_post₁] at hpost
    have htl : j + 1 ≤ (tab.length : Int) := by rw [len, size_eq, pre₂]; norm_num; vjl_lia
    try simp only [Obl]
    exact mirror_writeD tab fast dd ee j e res (by vjl_lia) (by vjl_lia) htl flen fmir
      (fval_fuse e dd ee j i l cf lenf lim add res islen el hl1 hj2 inflate_fconst__inbounds_post₂
        inflate_fconst__inbounds_post₃ inflate_fconst__inbounds_post₄ inflate_fconst__inbounds_post₅
        inflate_fconst__inbounds_post₆ hpost)
  case «inflate_littab!.loop5.bounds.fast[j]» =>
    have hjs : j < size := by with_reducible assumption
    rw [size_eq, pre₂] at hjs
    norm_num at hjs
    try simp only [Obl]
    constructor <;> vjl_lia
  case «inflate_littab!.loop5.overflow.add(i)» =>
    lt_pre5
    have hil : i * 1 ≤ i * 2 ^ l.toNat := mul_le_mul_of_nonneg_left hpl1 i_low
    have := codeOf_nonneg code.toNat l.toNat
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_littab!.loop5.overflow.add(i).2» =>
    lt_pre5
    have hil : i * 1 ≤ i * 2 ^ l.toNat := mul_le_mul_of_nonneg_left hpl1 i_low
    have := codeOf_nonneg code.toNat l.toNat
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_littab!.loop5.inv.loop5.base.j_mod» =>
    lt_pre5
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia), Int.add_emod_right, j_mod]
  case «inflate_littab!.loop5.inv.loop5.2.base.j_mod» =>
    lt_pre5
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia), Int.add_emod_right, j_mod]
  case «inflate_littab!.loop5.inv.loop5.i_eq» =>
    lt_pre5
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia), i_eq]; ring
  case «inflate_littab!.loop5.inv.loop5.2.i_eq» =>
    lt_pre5
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia), i_eq]; ring
  case «inflate_littab!.loop5.inv.loop5.base.tab_eq» =>
    lt_pre5
    have hz : tab⟦j + 1⟧ = 0 := by with_reducible assumption
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia)]
    intro t ht
    have hlen : (tab.length : Int) = size := len
    rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    by_cases htj : (t : Int) = j
    · rw [if_pos (by vjl_lia), if_pos (by vjl_lia)]
      have h0 := tab_eq t ht
      rw [if_neg (by vjl_lia), tab_cast tab t j htj, hz] at h0
      have hv := partialDec_val count sorted hsym t l.toNat (count⟦l + 1⟧ - c) (by vjl_lia)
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
  case «inflate_littab!.loop5.inv.loop5.2.base.tab_eq» =>
    lt_pre5
    have hnz : ¬tab⟦j + 1⟧ = 0 := by with_reducible assumption
    rw [shl1_i64 _ (by vjl_lia) (by vjl_lia)]
    intro t ht
    by_cases htj : (t : Int) = j
    · have h0 := tab_eq t ht
      rw [if_neg (by vjl_lia), tab_cast tab t j htj] at h0
      have hv := partialDec_val count sorted hsym t l.toNat (count⟦l + 1⟧ - c) (by vjl_lia)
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
  case «inflate_littab!.loop5.inv.loop3.base.tab_eq» =>
    lt_pre5
    intro t ht
    rw [tab_eq t ht, if_pos (by vjl_lia)]
    ring_nf
  case «inflate_littab!.loop5.overflow.add(idx)» =>
    lt_pre5
    exact i64_in (by vjl_lia) (by vjl_lia)

end Inflate
