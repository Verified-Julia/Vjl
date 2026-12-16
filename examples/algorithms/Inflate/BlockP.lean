import Inflate.Program
import Inflate.Steps

open Vjl Vjl.Logic

namespace Inflate

set_option maxHeartbeats 800000 in
theorem inflate_block!.proof : inflate_block!.Obligations := by
  vjl_auto2 keep
  case «inflate_block!.entry.inv.loop1» =>
    refine ⟨rfl, rfl, rfl, pre₇, by vjl_lia, by vjl_lia, by vjl_lia, ⟨le_rfl, fun _ => same_refl _ _ _ _, fun h1 h2 => by vjl_lia⟩⟩
  all_goals
    rename BlockTabs _ _ _ _ _ _ _ _ => htabs
    try (rename BlockLoop _ _ _ _ _ _ _ _ _ _ _ _ => hinv)
    try dsimp only at *
  all_goals first
    | exact htabs.lit
    | exact htabs.dist
    | skip
  all_goals try (
    rw [hinv.input] at inflate_refill__inbounds_post₁)
  all_goals try (
    rename _ = tabE 0 (idec litcount litsorted (Int.toNat b1) 1 15) => he1
    subst he1)
  all_goals try (
    have hv1 := idec_val litcount litsorted htabs.lit.sorted_sym b1.toNat 1 15
    generalize hr1 : idec litcount litsorted b1.toNat 1 15 = r1 at *
    have hf1 := tabE0_fields r1 (by rcases hv1 with h | h; left; exact h; right; vjl_lia)
    obtain ⟨g1, g2, g3, g4⟩ := u32_fields (tabE 0 r1) hf1.1 hf1.2.1
    simp only [g1, g2, g3, g4, hf1.2.2.1] at *
    have hb1 := window_range inflate_refill__inbounds_post₁
    have hr1b : 0 ≤ r1.2 ∧ r1.2 ≤ 15 := by rcases hv1 with h | h; rw [h]; vjl_lia; vjl_lia
    have hs1 := lshr_b b1 r1.2 hb1.1 hb1.2 hr1b.1 (by vjl_lia)
    simp only [hs1] at *)
  all_goals try (
    simp only [Int.toNat_natCast] at *
    rename _ = tabE 0 (idec litcount litsorted (b1.toNat / 2 ^ r1.2.toNat) 1 15) => he2
    subst he2
    have hv2 := idec_val litcount litsorted htabs.lit.sorted_sym (b1.toNat / 2 ^ r1.2.toNat) 1 15
    generalize hr2 : idec litcount litsorted (b1.toNat / 2 ^ r1.2.toNat) 1 15 = r2 at *
    have hf2 := tabE0_fields r2 (by rcases hv2 with h | h; left; exact h; right; vjl_lia)
    obtain ⟨k1, k2, k3, k4⟩ := u32_fields (tabE 0 r2) hf2.1 hf2.2.1
    simp only [k1, k2, k3, k4, hf2.2.2.1] at *
    have hw2 := window_shift inflate_refill__inbounds_post₁ hr1b.1 (by vjl_lia)
    have hb2 := window_range hw2
    have hr2b : 0 ≤ r2.2 ∧ r2.2 ≤ 15 := by rcases hv2 with h | h; rw [h]; vjl_lia; vjl_lia
    have hs2 := lshr_b _ r2.2 hb2.1 hb2.2 hr2b.1 (by vjl_lia)
    simp only [hs2, Int.toNat_natCast] at *)
  case «inflate_block!.loop1.post(b1,i1,c1,op,-1)» =>
    have hc64 : c1 < 64 := inflate_refill__inbounds_post₁.high
    refine ⟨hinv.len, hinv.input, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    exact fail_inv_far hinv (by vjl_lia)
  case «inflate_block!.loop1.pre.inflate_refill__inbounds» =>
    have hlen0 := hinv.len
    have hw := hinv.window
    rw [← hinv.input] at hw
    exact ⟨pre₁, by vjl_lia, by vjl_lia, by have := hinv.ip_le; vjl_lia, hw⟩
  all_goals try (
    have hc64 : c1 < 64 := inflate_refill__inbounds_post₁.high
    have hinv1 := inv_refill hinv inflate_refill__inbounds_post₁ inflate_refill__inbounds_post₃ (by vjl_lia)
    have hlim := hinv.lim_eq
    have hlen0 := hinv.len
    have hop1 := hinv.op_low
    have hop2 := hinv.op_high)
  case «inflate_block!.loop1.post(_,i1,_,op,-1)» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk : tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hlit : r1.1 < 256 := ((hf1.2.2.2.1 h2).1 hk)
    have hl : lim < op := by with_reducible assumption
    refine ⟨hinv.len, hinv.input, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    have := fail_inv_lit htabs hinv1 pre₁ (by vjl_lia) pre₆ (by vjl_lia) hl (by rw [hr1]; exact h2) (by rw [hr1]; exact hlit)
    exact this
  case «inflate_block!.loop1.post(_,i1,_,_,-1)» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk : tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hlit : r1.1 < 256 := ((hf1.2.2.2.1 h2).1 hk)
    have hbyte : tabE 0 r1 / 65536 % 256 = r1.1 := by
      rw [hf1.2.2.2.2.1 h2 hlit]; rcases hv1 with h | h; · rw [h] at h2; exact absurd rfl h2
      · exact Int.emod_eq_of_lt h.1 (by vjl_lia)
    have A := inv_lit htabs hinv1 pre₁ (by vjl_lia) pre₆ (by vjl_lia) (by vjl_lia) (by rw [hr1]; exact h2) (by rw [hr1]; exact hlit)
    rw [hr1] at A
    have hv2' := hv2
    have h2b : r2.2 ≠ 0 := by with_reducible assumption
    have hkb : tabE 0 r2 / 256 % 256 = 0 := by with_reducible assumption
    have hlit2 : r2.1 < 256 := ((hf2.2.2.2.1 h2b).1 hkb)
    have hl : lim < op + 1 := by with_reducible assumption
    rw [hbyte]
    have hopl : ((nin.toNat : Nat) : Int) < op := by
      rw [Int.toNat_of_nonneg pre₁]; exact lt_of_lt_of_le (lt_add_one nin) hinv.op_low
    refine ⟨by rw [length_iset]; exact hinv.len, by rw [take_iset_of_lt _ _ _ _ hopl]; exact hinv.input, by simp,
      fun h => absurd h (by decide), fun _ => ?_⟩
    have := fail_inv_lit htabs A pre₁ (by vjl_lia) pre₆ (by vjl_lia) hl (by simp only [Int.toNat_natCast, hr2]; exact h2b)
      (by simp only [Int.toNat_natCast, hr2]; exact hlit2)
    exact this
  case «inflate_block!.loop1.inv.loop1» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk : tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hlit : r1.1 < 256 := ((hf1.2.2.2.1 h2).1 hk)
    have hbyte : tabE 0 r1 / 65536 % 256 = r1.1 := by
      rw [hf1.2.2.2.2.1 h2 hlit]; rcases hv1 with h | h; · rw [h] at h2; exact absurd rfl h2
      · exact Int.emod_eq_of_lt h.1 (by vjl_lia)
    have A := inv_lit htabs hinv1 pre₁ (by vjl_lia) pre₆ (by vjl_lia) (by vjl_lia) (by rw [hr1]; exact h2) (by rw [hr1]; exact hlit)
    rw [hr1] at A
    have h2b : r2.2 ≠ 0 := by with_reducible assumption
    have hkb : tabE 0 r2 / 256 % 256 = 0 := by with_reducible assumption
    have hlit2 : r2.1 < 256 := ((hf2.2.2.2.1 h2b).1 hkb)
    have hbyte2 : tabE 0 r2 / 65536 % 256 = r2.1 := by
      rw [hf2.2.2.2.2.1 h2b hlit2]; rcases hv2 with h | h; · rw [h] at h2b; exact absurd rfl h2b
      · exact Int.emod_eq_of_lt h.1 (by vjl_lia)
    have B := inv_lit htabs A pre₁ (by vjl_lia) pre₆ (by vjl_lia) (by vjl_lia) (by simp only [Int.toNat_natCast, hr2]; exact h2b)
      (by simp only [Int.toNat_natCast, hr2]; exact hlit2)
    simp only [Int.toNat_natCast, hr2] at B
    rw [hbyte, hbyte2, show c1 - r1.2 - r2.2 = c1 - r1.2 - r2.2 from rfl]
    exact B
  case «inflate_block!.loop1.inv.loop1.2» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk : tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hlit : r1.1 < 256 := ((hf1.2.2.2.1 h2).1 hk)
    have hbyte : tabE 0 r1 / 65536 % 256 = r1.1 := by
      rw [hf1.2.2.2.2.1 h2 hlit]; rcases hv1 with h | h; · rw [h] at h2; exact absurd rfl h2
      · exact Int.emod_eq_of_lt h.1 (by vjl_lia)
    have A := inv_lit htabs hinv1 pre₁ (by vjl_lia) pre₆ (by vjl_lia) (by vjl_lia) (by rw [hr1]; exact h2) (by rw [hr1]; exact hlit)
    rw [hr1] at A
    rw [hbyte]
    exact A
  case «inflate_block!.loop1.inv.loop1.3» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk : tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hlit : r1.1 < 256 := ((hf1.2.2.2.1 h2).1 hk)
    have hbyte : tabE 0 r1 / 65536 % 256 = r1.1 := by
      rw [hf1.2.2.2.2.1 h2 hlit]; rcases hv1 with h | h; · rw [h] at h2; exact absurd rfl h2
      · exact Int.emod_eq_of_lt h.1 (by vjl_lia)
    have A := inv_lit htabs hinv1 pre₁ (by vjl_lia) pre₆ (by vjl_lia) (by vjl_lia) (by rw [hr1]; exact h2) (by rw [hr1]; exact hlit)
    rw [hr1] at A
    rw [hbyte]
    exact A
  case «inflate_block!.loop1.post(b1,i1,c1,op,-1).2» =>
    have hz : r1.2 = 0 := by with_reducible assumption
    refine ⟨hinv.len, hinv.input, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    exact fail_inv_sym htabs hinv1 pre₁ (by vjl_lia) pre₆ (by vjl_lia) (Or.inl (by rw [hr1]; exact hz))
  case «inflate_block!.loop1.post(b1,i1,c1,op,-1).3» =>
    have hz : r1.2 = 0 := by with_reducible assumption
    refine ⟨hinv.len, hinv.input, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    exact fail_inv_sym htabs hinv1 pre₁ (by vjl_lia) pre₆ (by vjl_lia) (Or.inl (by rw [hr1]; exact hz))
  case «inflate_block!.loop1.post(_,i1,_,op,0).2» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk1 : ¬tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hs256 : ¬r1.1 < 256 := fun h => hk1 ((hf1.2.2.2.1 h2).2 h)
    have heob : r1.1 = 256 := by
      by_contra hne
      by_cases h3 : 286 ≤ r1.1
      · have := hf1.2.2.2.2.2.2.1 h2 h3; lia
      · have := (hf1.2.2.2.2.2.2.2 h2 (by vjl_lia) (by vjl_lia)).1; lia
    have pe := post_eob htabs hinv1 pre₁ (by vjl_lia) pre₆ (by vjl_lia) (by rw [hr1]; exact h2) (by rw [hr1]; exact heob)
    rw [hr1] at pe
    exact ⟨hinv.len, hinv.input, by simp, fun _ => ⟨pe.1, by vjl_lia, hop1, hop2, pe.2⟩, fun h => absurd rfl h⟩
  case «inflate_block!.loop1.post(_,i1,_,op,-1).3» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk1 : ¬tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hk2 : ¬tabE 0 r1 / 256 % 4 = 2 := by with_reducible assumption
    have hs256 : ¬r1.1 < 256 := fun h => hk1 ((hf1.2.2.2.1 h2).2 h)
    have hbad : 285 < r1.1 := by
      by_contra hne
      by_cases h3 : r1.1 = 256
      · exact hk2 (hf1.2.2.2.2.2.1 h2 h3)
      · have := (hf1.2.2.2.2.2.2.2 h2 (by vjl_lia) (by vjl_lia)).1; lia
    have hr2b' : 1 ≤ r1.2 := by vjl_lia
    refine ⟨hinv.len, hinv.input, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    exact fail_inv_sym htabs hinv1 pre₁ (by vjl_lia) pre₆ (by vjl_lia) (Or.inr ⟨by rw [hr1]; exact hr2b', by rw [hr1]; exact hbad⟩)
  all_goals try (
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk1 : ¬tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hk2 : ¬tabE 0 r1 / 256 % 4 = 2 := by with_reducible assumption
    have hk3 : ¬tabE 0 r1 / 256 % 4 = 3 := by with_reducible assumption
    have hs256 : ¬r1.1 < 256 := fun h => hk1 ((hf1.2.2.2.1 h2).2 h)
    have hs1 : r1.1 ≠ 256 := fun h => hk2 (hf1.2.2.2.2.2.1 h2 h)
    have hs2 : r1.1 < 286 := by by_contra h; exact hk3 (hf1.2.2.2.2.2.2.1 h2 (by vjl_lia))
    obtain ⟨_, hX, hBase⟩ := hf1.2.2.2.2.2.2.2 h2 (by vjl_lia) (by vjl_lia)
    have hld := ld_unfold distcount distsorted (b1.toNat / 2 ^ r1.2.toNat) (tabE 0 r1) _ _ hX hBase
    have hlx := lextra_bound (r1.1 - 257) (by vjl_lia) (by vjl_lia)
    have hlb := lbase_bound (r1.1 - 257) (by vjl_lia) (by vjl_lia))
  case «inflate_block!.loop1.pre.inflate_lendist__inbounds.2» =>
    refine ⟨hf1.1, by have := hf1.2.1; vjl_lia, by rw [hX]; vjl_lia, htabs.dist⟩
  all_goals try (
    rw [hld.1] at inflate_lendist__inbounds_post₁
    rw [hld.2.1] at inflate_lendist__inbounds_post₃
    rw [hld.2.2.1, hld.2.2.2, Int.toNat_natCast] at inflate_lendist__inbounds_post₄
    have hlpos : 0 ≤ len := by rw [inflate_lendist__inbounds_post₁]; vjl_lia
    have hlmax : len ≤ 290 := by
      rw [inflate_lendist__inbounds_post₁]
      have : ((b1.toNat / 2 ^ r1.2.toNat % 2 ^ (lextraL (r1.1 - 257)).toNat : Nat) : Int) < 2 ^ (lextraL (r1.1 - 257)).toNat := by
        exact_mod_cast Nat.mod_lt _ (by positivity)
      have : (2 : Int) ^ (lextraL (r1.1 - 257)).toNat ≤ 2 ^ 5 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
      vjl_lia)
  case «inflate_block!.loop1.post(b3,i1,_,op,-1).4» =>
    refine ⟨hinv.len, hinv.input, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    have hbad : ¬((idec distcount distsorted (b1.toNat / 2 ^ r1.2.toNat / 2 ^ (lextraL (r1.1 - 257)).toNat) 1 15).2 ≠ 0 ∧
        (idec distcount distsorted (b1.toNat / 2 ^ r1.2.toNat / 2 ^ (lextraL (r1.1 - 257)).toNat) 1 15).1 < 30) := by
      intro h; have := inflate_lendist__inbounds_post₃.2 h; lia
    exact fail_match htabs hinv1 pre₁ (by vjl_lia) pre₆ inflate_refill__inbounds_post₂ r1 hr1.symm h2 (by vjl_lia) (by vjl_lia) _ rfl _ rfl _ rfl _ rfl (Or.inl hbad)
  case «inflate_block!.loop1.post(b3,i1,_,op,-1).5» =>
    refine ⟨hinv.len, hinv.input, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    have hst' : st = 0 := by vjl_lia
    have hfar : op - nin - 1 < dist := by with_reducible assumption
    obtain ⟨hu, hd, hb⟩ := inflate_lendist__inbounds_post₄ hst'
    exact fail_match htabs hinv1 pre₁ (by vjl_lia) pre₆ inflate_refill__inbounds_post₂ r1 hr1.symm h2 (by vjl_lia) (by vjl_lia) _ rfl _ rfl _ rfl _ rfl
      (Or.inr (Or.inl ⟨(inflate_lendist__inbounds_post₃.1 hst').1, (inflate_lendist__inbounds_post₃.1 hst').2, by rw [← hd]; exact hfar⟩))
  case «inflate_block!.loop1.post(b3,i1,_,op,-1).6» =>
    refine ⟨hinv.len, hinv.input, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    have hst' : st = 0 := by vjl_lia
    have hcap : lim < op + len - 1 := by with_reducible assumption
    obtain ⟨hu, hd, hb⟩ := inflate_lendist__inbounds_post₄ hst'
    exact fail_match htabs hinv1 pre₁ (by vjl_lia) pre₆ inflate_refill__inbounds_post₂ r1 hr1.symm h2 (by vjl_lia) (by vjl_lia) _ rfl _ rfl _ rfl _ rfl
      (Or.inr (Or.inr ⟨(inflate_lendist__inbounds_post₃.1 hst').1, (inflate_lendist__inbounds_post₃.1 hst').2, by rw [← hd]; vjl_lia, by rw [← inflate_lendist__inbounds_post₁]; exact hcap⟩))
  case «inflate_block!.loop1.pre.inflate_copy__inbounds!.2» =>
    have hst' : st = 0 := by vjl_lia
    obtain ⟨hu, hd, hb⟩ := inflate_lendist__inbounds_post₄ hst'
    have hdb : 1 ≤ dist := by
      rw [hd]
      have hv' := idec_val distcount distsorted htabs.dist.sorted_sym
        (b1.toNat / 2 ^ r1.2.toNat / 2 ^ (lextraL (r1.1 - 257)).toNat) 1 15
      have hok := inflate_lendist__inbounds_post₃.1 hst'
      rcases hv' with hv' | hv'
      · rw [hv'] at hok; exact absurd rfl hok.1
      · have := dbase_bound _ hv'.1 (by vjl_lia); vjl_lia
    have hbl : (buf.length : Int) < 2 ^ 56 := by have := hlen0; vjl_lia
    exact ⟨hdb, by vjl_lia, hlpos, by vjl_lia, hbl⟩
  case «inflate_block!.loop1.inv.loop1.5» =>
    have hst' : st = 0 := by vjl_lia
    obtain ⟨hu, hd, hb⟩ := inflate_lendist__inbounds_post₄ hst'
    rw [hu, hb]
    exact inv_match htabs hinv1 pre₁ (by vjl_lia) pre₆ inflate_refill__inbounds_post₂ r1 hr1.symm h2 (by vjl_lia) (by vjl_lia) _ rfl _ rfl (inflate_lendist__inbounds_post₃.1 hst') _ inflate_lendist__inbounds_post₁
      _ hd (by vjl_lia) (by vjl_lia) inflate_copy__inbounds!_post₁ inflate_copy__inbounds!_post₂
  all_goals try (
    have hused : 0 ≤ used ∧ used ≤ 33 := by
      rcases inflate_lendist__inbounds_post₂ with h | h
      · obtain ⟨hu, _, _⟩ := inflate_lendist__inbounds_post₄ h
        have hok := inflate_lendist__inbounds_post₃.1 h
        have hv' := idec_val distcount distsorted htabs.dist.sorted_sym
          (b1.toNat / 2 ^ r1.2.toNat / 2 ^ (lextraL (r1.1 - 257)).toNat) 1 15
        rcases hv' with hv' | hv'
        · rw [hv'] at hok; exact absurd rfl hok.1
        · have := dextra_bound _ hv'.1 (by vjl_lia); rw [hu]; vjl_lia
      · have := inflate_lendist__inbounds_post₅ (by vjl_lia); vjl_lia)
  vjl_at "inflate_block!.loop1.measure" =>
    simp only [Measure.Lt, Measure.lt, Measure.maxLength, List.length]
    refine ⟨by decide, Or.inl ?_⟩
    vjl_lia
  all_goals try (
    exfalso
    have h1 : ¬r1.2 ≠ 0 := by with_reducible assumption
    have h2 : ¬r1.2 = 0 := by with_reducible assumption
    exact h1 h2)
  all_goals try (
    have hlen0 := hinv.len
    have hip := hinv.ip_le
    have hop2 := hinv.op_high
    have hop1 := hinv.op_low
    have hlim := hinv.lim_eq)
  all_goals try (
    have hc64 : c1 < 64 := inflate_refill__inbounds_post₁.high)
  all_goals try (have hi9 : ¬nin + 9 < i1 := by with_reducible assumption)
  all_goals first
    | decide
    | exact i64_in (by vjl_lia) (by vjl_lia)
    | (constructor <;> vjl_lia)
    | skip

end Inflate
