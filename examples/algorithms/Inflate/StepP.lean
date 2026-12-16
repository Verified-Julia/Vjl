import Inflate.RunP

open Vjl Vjl.Logic

namespace Inflate

theorem inflate_step!.proof : inflate_step!.Obligations := by
  vjl_auto2 keep
  case «inflate_step!.entry.pre.inflate_litsym__inbounds» => exact pre₉.lit
  all_goals
    subst inflate_litsym__inbounds_post
    have hinv := loop_refl buf nin ip0 cnt0 op0 hdr bb0 pre₁ (by vjl_lia) (by vjl_lia) pre₅ pre₈
    have hv1 := idec_val litcount litsorted pre₉.lit.sorted_sym bb0.toNat 1 15
    generalize hr1 : idec litcount litsorted bb0.toNat 1 15 = r1 at *
    have hf1 := tabE0_fields r1 (by rcases hv1 with h | h; left; exact h; right; vjl_lia)
    obtain ⟨g1, g2, g3, g4⟩ := u32_fields (tabE 0 r1) hf1.1 hf1.2.1
    simp only [g1, g2, g3, g4, hf1.2.2.1] at *
    have hb1 := window_range pre₈
    have hr1b : 0 ≤ r1.2 ∧ r1.2 ≤ 15 := by rcases hv1 with h | h; rw [h]; vjl_lia; vjl_lia
    have hs1 := lshr_b bb0 r1.2 hb1.1 hb1.2 hr1b.1 (by vjl_lia)
    simp only [hs1] at *
    try dsimp only at *
  case «inflate_step!.entry.post(bb0,cnt0,op0,-1)» =>
    have hz : r1.2 = 0 := by with_reducible assumption
    simp only [Obl]
    exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨by trivial, by trivial,
      fail_inv_sym pre₉ hinv pre₁ (by vjl_lia) pre₆ (by vjl_lia) (Or.inl (by rw [hr1]; exact hz))⟩⟩
  case «inflate_step!.entry.post(_,_,_,0)» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk : tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hlit : r1.1 < 256 := ((hf1.2.2.2.1 h2).1 hk)
    have hbyte : tabE 0 r1 / 65536 % 256 = r1.1 := by
      rw [hf1.2.2.2.2.1 h2 hlit]; rcases hv1 with h | h; · rw [h] at h2; exact absurd rfl h2
      · exact Int.emod_eq_of_lt h.1 (by vjl_lia)
    have A := inv_lit pre₉ hinv pre₁ (by vjl_lia) pre₆ (by vjl_lia) (by vjl_lia) (by rw [hr1]; exact h2) (by rw [hr1]; exact hlit)
    rw [hr1] at A
    have hr2 : 1 ≤ r1.2 := by vjl_lia
    simp only [Obl, hbyte, length_iset]
    exact ⟨by decide, fun _ => ⟨A, by vjl_lia, by vjl_lia⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  case «inflate_step!.entry.post(_,_,op0,1)» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk1 : ¬tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hs256 : ¬r1.1 < 256 := fun h => hk1 ((hf1.2.2.2.1 h2).2 h)
    have heob : r1.1 = 256 := by
      by_contra hne
      by_cases h3 : 286 ≤ r1.1
      · have := hf1.2.2.2.2.2.2.1 h2 h3; lia
      · have := (hf1.2.2.2.2.2.2.2 h2 (by vjl_lia) (by vjl_lia)).1; lia
    have pe := post_eob pre₉ hinv pre₁ (by vjl_lia) pre₆ (by vjl_lia) (by rw [hr1]; exact h2) (by rw [hr1]; exact heob)
    rw [hr1] at pe
    simp only [Obl]
    exact ⟨by decide, fun h => absurd h (by decide), fun _ => ⟨by trivial, by trivial, pe.1, pe.2⟩,
      fun h => absurd h (by decide)⟩
  case «inflate_step!.entry.post(_,_,op0,-1)» =>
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
    simp only [Obl]
    exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨by trivial, by trivial,
      fail_inv_sym pre₉ hinv pre₁ (by vjl_lia) pre₆ (by vjl_lia) (Or.inr ⟨by rw [hr1]; exact hr2b', by rw [hr1]; exact hbad⟩)⟩⟩
  case «inflate_step!.entry.pre.inflate_lendist__inbounds» =>
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk1 : ¬tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hk2 : ¬tabE 0 r1 / 256 % 4 = 2 := by with_reducible assumption
    have hk3 : ¬tabE 0 r1 / 256 % 4 = 3 := by with_reducible assumption
    have hs256 : ¬r1.1 < 256 := fun h => hk1 ((hf1.2.2.2.1 h2).2 h)
    have hs1 : r1.1 ≠ 256 := fun h => hk2 (hf1.2.2.2.2.2.1 h2 h)
    have hs2 : r1.1 < 286 := by by_contra h; exact hk3 (hf1.2.2.2.2.2.2.1 h2 (by vjl_lia))
    obtain ⟨_, hX, hBase⟩ := hf1.2.2.2.2.2.2.2 h2 (by vjl_lia) (by vjl_lia)
    have hlx := lextra_bound (r1.1 - 257) (by vjl_lia) (by vjl_lia)
    simp only [Obl]
    exact ⟨hf1.1, by have := hf1.2.1; vjl_lia, by rw [hX]; vjl_lia, pre₉.dist⟩
  all_goals try (
    have h2 : r1.2 ≠ 0 := by with_reducible assumption
    have hk1 : ¬tabE 0 r1 / 256 % 256 = 0 := by with_reducible assumption
    have hk2 : ¬tabE 0 r1 / 256 % 4 = 2 := by with_reducible assumption
    have hk3 : ¬tabE 0 r1 / 256 % 4 = 3 := by with_reducible assumption
    have hs256 : ¬r1.1 < 256 := fun h => hk1 ((hf1.2.2.2.1 h2).2 h)
    have hs1 : r1.1 ≠ 256 := fun h => hk2 (hf1.2.2.2.2.2.1 h2 h)
    have hs2 : r1.1 < 286 := by by_contra h; exact hk3 (hf1.2.2.2.2.2.2.1 h2 (by vjl_lia))
    obtain ⟨_, hX, hBase⟩ := hf1.2.2.2.2.2.2.2 h2 (by vjl_lia) (by vjl_lia)
    have hld := ld_unfold distcount distsorted (bb0.toNat / 2 ^ r1.2.toNat) (tabE 0 r1) _ _ hX hBase
    have hlx := lextra_bound (r1.1 - 257) (by vjl_lia) (by vjl_lia)
    have hlb := lbase_bound (r1.1 - 257) (by vjl_lia) (by vjl_lia)
    rw [hld.1] at inflate_lendist__inbounds_post₁
    rw [hld.2.1] at inflate_lendist__inbounds_post₃
    rw [hld.2.2.1, hld.2.2.2, Int.toNat_natCast] at inflate_lendist__inbounds_post₄
    have hlpos : 0 ≤ len := by rw [inflate_lendist__inbounds_post₁]; vjl_lia
    have hlmax : len ≤ 290 := by
      rw [inflate_lendist__inbounds_post₁]
      have : ((bb0.toNat / 2 ^ r1.2.toNat % 2 ^ (lextraL (r1.1 - 257)).toNat : Nat) : Int) <
          2 ^ (lextraL (r1.1 - 257)).toNat := by
        exact_mod_cast Nat.mod_lt _ (by positivity)
      have : (2 : Int) ^ (lextraL (r1.1 - 257)).toNat ≤ 2 ^ 5 := pow_le_pow_right₀ (by vjl_lia) (by vjl_lia)
      vjl_lia)
  case «inflate_step!.entry.post(b3,_,op0,-1)» =>
    have hbad : ¬((idec distcount distsorted (bb0.toNat / 2 ^ r1.2.toNat / 2 ^ (lextraL (r1.1 - 257)).toNat) 1 15).2 ≠ 0 ∧
        (idec distcount distsorted (bb0.toNat / 2 ^ r1.2.toNat / 2 ^ (lextraL (r1.1 - 257)).toNat) 1 15).1 < 30) := by
      intro h; have := inflate_lendist__inbounds_post₃.2 h; lia
    simp only [Obl]
    exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨by trivial, by trivial,
      fail_match pre₉ hinv pre₁ (by vjl_lia) pre₆ pre₇ r1 hr1.symm h2 (by vjl_lia) (by vjl_lia) _ rfl _ rfl _ rfl _ rfl
        (Or.inl hbad)⟩⟩
  case «inflate_step!.entry.post(b3,_,op0,-1).2» =>
    have hst' : st = 0 := by vjl_lia
    have hfar : op0 - nin - 1 < dist := by with_reducible assumption
    obtain ⟨hu, hd, hb⟩ := inflate_lendist__inbounds_post₄ hst'
    simp only [Obl]
    exact ⟨by decide, fun h => absurd h (by decide), fun h => absurd h (by decide), fun _ => ⟨by trivial, by trivial,
      fail_match pre₉ hinv pre₁ (by vjl_lia) pre₆ pre₇ r1 hr1.symm h2 (by vjl_lia) (by vjl_lia) _ rfl _ rfl _ rfl _ rfl
        (Or.inr (Or.inl ⟨(inflate_lendist__inbounds_post₃.1 hst').1, (inflate_lendist__inbounds_post₃.1 hst').2, by rw [← hd]; exact hfar⟩))⟩⟩
  case «inflate_step!.entry.pre.inflate_copy__inbounds!» =>
    have hst' : st = 0 := by vjl_lia
    obtain ⟨hu, hd, hb⟩ := inflate_lendist__inbounds_post₄ hst'
    have hdb : 1 ≤ dist := by
      rw [hd]
      have hv' := idec_val distcount distsorted pre₉.dist.sorted_sym
        (bb0.toNat / 2 ^ r1.2.toNat / 2 ^ (lextraL (r1.1 - 257)).toNat) 1 15
      have hok := inflate_lendist__inbounds_post₃.1 hst'
      rcases hv' with hv' | hv'
      · rw [hv'] at hok; exact absurd rfl hok.1
      · have := dbase_bound _ hv'.1 (by vjl_lia); vjl_lia
    simp only [Obl]
    exact ⟨hdb, by vjl_lia, hlpos, by vjl_lia, pre₄⟩
  case «inflate_step!.entry.post(b3,_,_,0)» =>
    have hst' : st = 0 := by vjl_lia
    obtain ⟨hu, hd, hb⟩ := inflate_lendist__inbounds_post₄ hst'
    have M := inv_match pre₉ hinv pre₁ (by vjl_lia) pre₆ pre₇ r1 hr1.symm h2 (by vjl_lia) (by vjl_lia) _ rfl _ rfl (inflate_lendist__inbounds_post₃.1 hst') _
      inflate_lendist__inbounds_post₁ _ hd (by vjl_lia) (by vjl_lia) inflate_copy__inbounds!_post₁ inflate_copy__inbounds!_post₂
    have hu0 : 0 ≤ used := by
      rw [hu]
      have hv' := idec_val distcount distsorted pre₉.dist.sorted_sym
        (bb0.toNat / 2 ^ r1.2.toNat / 2 ^ (lextraL (r1.1 - 257)).toNat) 1 15
      have hok := inflate_lendist__inbounds_post₃.1 hst'
      rcases hv' with hv' | hv'
      · rw [hv'] at hok; exact absurd rfl hok.1
      · have := dextra_bound _ hv'.1 (by vjl_lia); vjl_lia
    rw [hu] at hu0
    have hr2 : 1 ≤ r1.2 := by vjl_lia
    simp only [Obl]
    rw [hu, hb, inflate_copy__inbounds!_post₁]
    exact ⟨by decide, fun _ => ⟨M, by vjl_lia, by vjl_lia⟩, fun h => absurd h (by decide), fun h => absurd h (by decide)⟩
  case «inflate_step!.entry.overflow.sub(cnt0,res,used)» =>
    have hused : 0 ≤ used ∧ used ≤ 33 := by
      rcases inflate_lendist__inbounds_post₂ with h | h
      · obtain ⟨hu, _, _⟩ := inflate_lendist__inbounds_post₄ h
        have hok := inflate_lendist__inbounds_post₃.1 h
        have hv' := idec_val distcount distsorted pre₉.dist.sorted_sym
          (bb0.toNat / 2 ^ r1.2.toNat / 2 ^ (lextraL (r1.1 - 257)).toNat) 1 15
        rcases hv' with hv' | hv'
        · rw [hv'] at hok; exact absurd rfl hok.1
        · have := dextra_bound _ hv'.1 (by vjl_lia); rw [hu]; vjl_lia
      · have := inflate_lendist__inbounds_post₅ (by vjl_lia); vjl_lia
    have := pre₇; have hc64 := pre₈.high
    exact i64_in (by vjl_lia) (by vjl_lia)
  all_goals try (
    simp only [Obl, IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, if_true]
    constructor <;> vjl_lia)

end Inflate
