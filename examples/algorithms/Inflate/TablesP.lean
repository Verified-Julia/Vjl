import Inflate.LitcodeP

open Vjl Vjl.Logic

namespace Inflate

theorem inflate_tables!.proof : inflate_tables!.Obligations := by
  vjl_vc
  all_goals
    try dsimp only at *
    try simp only [decide_eq_true_eq, decide_eq_false_iff_not] at *
  all_goals try (
    have := pre₉.littab_len
    have := pre₉.distab_len
    have := pre₉.litsorted_len
    have := pre₉.litcount_len
    have := pre₉.distsorted_len
    have := pre₉.distcount_len)
  case «inflate_tables!.entry.pre.inflate_fixed_lens!» =>
    simp only [Obl, true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (with_reducible assumption)
      | exact Ne.symm (by with_reducible assumption)
      | (rw [List.length_replicate]; rfl)
      | (rw [pre₉.littab_len]; rfl)
      | (rw [pre₉.distab_len]; rfl)
      | exact pre₉.litsorted_sym
      | exact pre₉.distsorted_sym
      | vjl_lia
      | (norm_num; done)
  case «inflate_tables!.entry.pre.inflate_litcode!» =>
    have hb1 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 = 1 := by vjl_lia
    simp only [Obl, true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (with_reducible assumption)
      | exact Ne.symm (by with_reducible assumption)
      | (rw [List.length_replicate]; rfl)
      | (rw [pre₉.littab_len]; rfl)
      | (rw [pre₉.distab_len]; rfl)
      | exact pre₉.litsorted_sym
      | exact pre₉.distsorted_sym
      | vjl_lia
      | exact pre₉.littab_len
      | exact pre₁₀
      | (have hdl : distab'.length = distab.length := by with_reducible assumption
         rw [hdl]; exact pre₉.distab_len)
      | (norm_num; done)
      | (intro k h1 h2; have e := inflate_fixed_lens!_post₃ (k - 1) (by vjl_lia) (by vjl_lia); rw [show k - 1 + 1 = k by ring] at e; rw [e]; unfold fixL; split_ifs <;> norm_num)
  case «inflate_tables!.entry.pre.inflate_code!» =>
    have hb1 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 = 1 := by vjl_lia
    simp only [Obl, true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (with_reducible assumption)
      | exact Ne.symm (by with_reducible assumption)
      | (rw [List.length_replicate]; rfl)
      | (rw [pre₉.littab_len]; rfl)
      | (rw [pre₉.distab_len]; rfl)
      | exact pre₉.litsorted_sym
      | exact pre₉.distsorted_sym
      | vjl_lia
      | (norm_num; done)
      | (intro k h1 h2; have e := inflate_fixed_lens!_post₄ (k - 1) (by vjl_lia) (by vjl_lia); rw [show k - 1 + 1 = k by ring] at e; rw [e]; norm_num)
  case «inflate_tables!.entry.post(bb0,ip0,cnt0,-1)» =>
    have hk1 : kind = 1 := by with_reducible assumption
    have hb1 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 = 1 := by vjl_lia
    exact (code_fixed_ok hk1 (by with_reducible assumption) inflate_code!_post₈).elim
  case «inflate_tables!.entry.post(bb0,ip0,cnt0,-1).2» =>
    have hk1 : kind = 1 := by with_reducible assumption
    have hb1 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 = 1 := by vjl_lia
    exact (code_fixed_ok hk1 (by with_reducible assumption) inflate_litcode!_post₉).elim
  case «inflate_tables!.entry.post(bb0,ip0,cnt0,0)» =>
    have hb1 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 = 1 := by vjl_lia
    have hL := inflate_litcode!_post₈
    obtain ⟨symL, canL, fastL⟩ := hL (ok0 _ inflate_litcode!_post₇ (by with_reducible assumption))
    have hD := inflate_code!_post₇
    obtain ⟨symD, canD⟩ := hD (ok0 _ inflate_code!_post₆ (by with_reducible assumption))
    refine ⟨arrs6_step pre₉ inflate_litcode!_post₁ inflate_litcode!_post₃ inflate_litcode!_post₄ inflate_litcode!_post₆ inflate_code!_post₁ inflate_code!_post₂ inflate_code!_post₃ inflate_code!_post₅, inflate_litcode!_post₂, by simp, fun h => absurd rfl h, fun _ => ⟨pre₆, by vjl_lia, ⟨by vjl_lia, ?_, ?_, symL, symD⟩, fastL, by simp, fun h => absurd h (by vjl_lia)⟩⟩
    · rw [← ll_fixed _ _ _ hb1 inflate_fixed_lens!_post₁ inflate_fixed_lens!_post₃]; exact canL
    · rw [← dl_fixed _ _ _ hb1 inflate_fixed_lens!_post₂ inflate_fixed_lens!_post₄]; exact canD
  case «inflate_tables!.entry.pre.inflate_dynamic!» =>
    have hk2 : kind = 2 := by
      have : ¬kind = 1 := by with_reducible assumption
      vjl_lia
    have hb2 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 ≠ 1 := by vjl_lia
    simp only [Obl, true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (with_reducible assumption)
      | exact Ne.symm hb2
      | (rw [List.length_replicate]; rfl)
      | (rw [pre₉.littab_len]; rfl)
      | (rw [pre₉.distab_len]; rfl)
      | exact pre₉.litsorted_sym
      | exact pre₉.distsorted_sym
      | vjl_lia
      | (norm_num; done)
  case «inflate_tables!.entry.post(b1,i1,c1,-1)» =>
    have hk2 : kind = 2 := by
      have : ¬kind = 1 := by with_reducible assumption
      vjl_lia
    have hb2 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 ≠ 1 := by vjl_lia
    have hno := inflate_dynamic!_post₄ (by vjl_lia)
    exact ⟨pre₉, by first | rfl | trivial, by simp, fun _ => ⟨hk2, fun hok => hno ⟨hok.1, hok.2.1, hok.2.2.1⟩⟩, fun h => absurd h (by decide)⟩
  case «inflate_tables!.entry.pre.inflate_copy_lens!» =>
    have hk2 : kind = 2 := by
      have : ¬kind = 1 := by with_reducible assumption
      vjl_lia
    have hb2 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 ≠ 1 := by vjl_lia
    have hd0 : dst = 0 := by
      have : ¬dst < 0 := by with_reducible assumption
      vjl_lia
    obtain ⟨dw, di, dpe, dp0, dnl, dnd, dsz, dcl, dle, dend, dlens⟩ := inflate_dynamic!_post₃ hd0
    obtain ⟨s1, s2, s3, s4⟩ := sizes_bounds _ _ dsz
    simp only [Obl, true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (with_reducible assumption)
      | exact Ne.symm hb2
      | (rw [List.length_replicate]; rfl)
      | (rw [pre₉.littab_len]; rfl)
      | (rw [pre₉.distab_len]; rfl)
      | exact pre₉.litsorted_sym
      | exact pre₉.distsorted_sym
      | vjl_lia
      | (norm_num; done)
  case «inflate_tables!.entry.pre.inflate_litcode!.2» =>
    have hk2 : kind = 2 := by
      have : ¬kind = 1 := by with_reducible assumption
      vjl_lia
    have hb2 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 ≠ 1 := by vjl_lia
    have hd0 : dst = 0 := by
      have : ¬dst < 0 := by with_reducible assumption
      vjl_lia
    obtain ⟨dw, di, dpe, dp0, dnl, dnd, dsz, dcl, dle, dend, dlens⟩ := inflate_dynamic!_post₃ hd0
    obtain ⟨s1, s2, s3, s4⟩ := sizes_bounds _ _ dsz
    have eL := ll_dyn _ litlens' lens' _ nl hb2 dnl dsz inflate_copy_lens!_post₁ inflate_copy_lens!_post₃ dlens
    have eD := dl_dyn _ distlens' lens' _ nl nd hb2 dnl dnd dsz inflate_copy_lens!_post₂ inflate_copy_lens!_post₄ dlens
    simp only [Obl, true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (with_reducible assumption)
      | exact Ne.symm hb2
      | (rw [List.length_replicate]; rfl)
      | (rw [pre₉.littab_len]; rfl)
      | (rw [pre₉.distab_len]; rfl)
      | exact pre₉.litsorted_sym
      | exact pre₉.distsorted_sym
      | vjl_lia
      | exact pre₉.littab_len
      | exact pre₁₀
      | (have hdl : distab'.length = distab.length := by with_reducible assumption
         rw [hdl]; exact pre₉.distab_len)
      | (norm_num; done)
      | (intro k h1 h2; have e := inflate_copy_lens!_post₃ (k - 1) (by vjl_lia) (by vjl_lia); have b := (dlens (k - 1) (by vjl_lia) (by vjl_lia)).2; rw [show k - 1 + 1 = k by ring] at e b; rw [e]; exact b)
  case «inflate_tables!.entry.post(b1,i1,c1,-1).3» =>
    have hk2 : kind = 2 := by
      have : ¬kind = 1 := by with_reducible assumption
      vjl_lia
    have hb2 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 ≠ 1 := by vjl_lia
    have hd0 : dst = 0 := by
      have : ¬dst < 0 := by with_reducible assumption
      vjl_lia
    obtain ⟨dw, di, dpe, dp0, dnl, dnd, dsz, dcl, dle, dend, dlens⟩ := inflate_dynamic!_post₃ hd0
    obtain ⟨s1, s2, s3, s4⟩ := sizes_bounds _ _ dsz
    have eL := ll_dyn _ litlens' lens' _ nl hb2 dnl dsz inflate_copy_lens!_post₁ inflate_copy_lens!_post₃ dlens
    have eD := dl_dyn _ distlens' lens' _ nl nd hb2 dnl dnd dsz inflate_copy_lens!_post₂ inflate_copy_lens!_post₄ dlens
    refine ⟨arrs6_step pre₉ inflate_litcode!_post₁ inflate_litcode!_post₃ inflate_litcode!_post₄ inflate_litcode!_post₆ inflate_code!_post₁ inflate_code!_post₂ inflate_code!_post₃ inflate_code!_post₅, inflate_litcode!_post₂, by simp, fun _ => ⟨hk2, fun hok => ?_⟩, fun h => absurd h (by decide)⟩
    have hp : Specs.huff_usable (litlens'.take nl.toNat) := by rw [eL]; exact hok.2.2.2.1
    exact use_fail inflate_litcode!_post₁₀ hk2 (by with_reducible assumption) hp
  case «inflate_tables!.entry.pre.inflate_code!.2» =>
    have hk2 : kind = 2 := by
      have : ¬kind = 1 := by with_reducible assumption
      vjl_lia
    have hb2 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 ≠ 1 := by vjl_lia
    have hd0 : dst = 0 := by
      have : ¬dst < 0 := by with_reducible assumption
      vjl_lia
    obtain ⟨dw, di, dpe, dp0, dnl, dnd, dsz, dcl, dle, dend, dlens⟩ := inflate_dynamic!_post₃ hd0
    obtain ⟨s1, s2, s3, s4⟩ := sizes_bounds _ _ dsz
    have eL := ll_dyn _ litlens' lens' _ nl hb2 dnl dsz inflate_copy_lens!_post₁ inflate_copy_lens!_post₃ dlens
    have eD := dl_dyn _ distlens' lens' _ nl nd hb2 dnl dnd dsz inflate_copy_lens!_post₂ inflate_copy_lens!_post₄ dlens
    simp only [Obl, true_and, and_true]
    repeat' apply And.intro
    all_goals first
      | exact True.intro
      | (with_reducible assumption)
      | exact Ne.symm hb2
      | (rw [List.length_replicate]; rfl)
      | (rw [pre₉.littab_len]; rfl)
      | (rw [pre₉.distab_len]; rfl)
      | exact pre₉.litsorted_sym
      | exact pre₉.distsorted_sym
      | vjl_lia
      | (norm_num; done)
      | (intro k h1 h2; have e := inflate_copy_lens!_post₄ (k - 1) (by vjl_lia) (by vjl_lia); have b := (dlens (nl + (k - 1)) (by vjl_lia) (by vjl_lia)).2; rw [show k - 1 + 1 = k by ring] at e; rw [e]; exact b)
  case «inflate_tables!.entry.post(b1,i1,c1,-1).2» =>
    have hk2 : kind = 2 := by
      have : ¬kind = 1 := by with_reducible assumption
      vjl_lia
    have hb2 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 ≠ 1 := by vjl_lia
    have hd0 : dst = 0 := by
      have : ¬dst < 0 := by with_reducible assumption
      vjl_lia
    obtain ⟨dw, di, dpe, dp0, dnl, dnd, dsz, dcl, dle, dend, dlens⟩ := inflate_dynamic!_post₃ hd0
    obtain ⟨s1, s2, s3, s4⟩ := sizes_bounds _ _ dsz
    have eL := ll_dyn _ litlens' lens' _ nl hb2 dnl dsz inflate_copy_lens!_post₁ inflate_copy_lens!_post₃ dlens
    have eD := dl_dyn _ distlens' lens' _ nl nd hb2 dnl dnd dsz inflate_copy_lens!_post₂ inflate_copy_lens!_post₄ dlens
    refine ⟨arrs6_step pre₉ rfl rfl pre₉.litcount_len pre₉.litsorted_sym inflate_code!_post₁ inflate_code!_post₂ inflate_code!_post₃ inflate_code!_post₅, by first | rfl | trivial, by simp, fun _ => ⟨hk2, fun hok => ?_⟩, fun h => absurd h (by decide)⟩
    have hp : Specs.huff_usable (distlens'.take nd.toNat) := by rw [eD]; exact hok.2.2.2.2
    exact use_fail inflate_code!_post₉ hk2 (by with_reducible assumption) hp
  case «inflate_tables!.entry.post(b1,i1,c1,0)» =>
    have hk2 : kind = 2 := by
      have : ¬kind = 1 := by with_reducible assumption
      vjl_lia
    have hb2 : bits (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 1) 2 ≠ 1 := by vjl_lia
    have hd0 : dst = 0 := by
      have : ¬dst < 0 := by with_reducible assumption
      vjl_lia
    obtain ⟨dw, di, dpe, dp0, dnl, dnd, dsz, dcl, dle, dend, dlens⟩ := inflate_dynamic!_post₃ hd0
    obtain ⟨s1, s2, s3, s4⟩ := sizes_bounds _ _ dsz
    have eL := ll_dyn _ litlens' lens' _ nl hb2 dnl dsz inflate_copy_lens!_post₁ inflate_copy_lens!_post₃ dlens
    have eD := dl_dyn _ distlens' lens' _ nl nd hb2 dnl dnd dsz inflate_copy_lens!_post₂ inflate_copy_lens!_post₄ dlens
    have hL := inflate_litcode!_post₈
    obtain ⟨symL, canL, fastL⟩ := hL (ok0 _ inflate_litcode!_post₇ (by with_reducible assumption))
    have hD := inflate_code!_post₇
    obtain ⟨symD, canD⟩ := hD (ok0 _ inflate_code!_post₆ (by with_reducible assumption))
    refine ⟨arrs6_step pre₉ inflate_litcode!_post₁ inflate_litcode!_post₃ inflate_litcode!_post₄ inflate_litcode!_post₆ inflate_code!_post₁ inflate_code!_post₂ inflate_code!_post₃ inflate_code!_post₅, inflate_litcode!_post₂, by simp, fun h => absurd rfl h, fun _ => ⟨dw, by vjl_lia, ⟨by vjl_lia, ?_, ?_, symL, symD⟩, fastL, fun h => absurd h (by vjl_lia),
      fun _ => ⟨⟨dsz, dcl, dle, ?_, ?_⟩, dend, dpe, dp0⟩⟩⟩
    · rw [← eL]; exact canL
    · rw [← eD]; exact canD
    · have h := use_ok hL inflate_litcode!_post₁₀ hk2 inflate_litcode!_post₇ (by with_reducible assumption)
      rw [eL] at h
      exact h
    · have h := use_ok hD inflate_code!_post₉ hk2 inflate_code!_post₆ (by with_reducible assumption)
      rw [eD] at h
      exact h
  all_goals first
    | exact i64_in (by norm_num) (by norm_num)
    | (simp only [Obl]; decide)
    | (simp only [Obl]; first | (with_reducible assumption) | exact Ne.symm (by with_reducible assumption))
    | (simp only [Obl, IntTy.max, IntTy.signed, IntTy.bits, if_true]; norm_num)
    | skip

end Inflate
