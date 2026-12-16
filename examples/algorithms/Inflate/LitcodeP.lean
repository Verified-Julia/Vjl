import Inflate.LittabP

open Vjl Vjl.Logic

namespace Inflate

theorem len_ne256 (e : Int) (h : e / 256 % 4 = 1) : e / 256 % 256 ≠ 0 := by
  intro h0
  have : e / 256 % 256 % 4 = e / 256 % 4 := Int.emod_emod_of_dvd _ (by norm_num)
  lia

theorem dE_ok (e g l x : Int) (hl : e % 32 = l) (hx : x = e / 1024 % 32) (hl1 : 1 ≤ l) :
    (dE g ≤ 11 - l - x ↔ fOk e g) := by
  have hx0 : 0 ≤ x := by rw [hx]; exact Int.emod_nonneg _ (by norm_num)
  have hm0 : 0 ≤ g % 32 := Int.emod_nonneg _ (by norm_num)
  have hy0 : 0 ≤ g / 1024 % 32 := Int.emod_nonneg _ (by norm_num)
  unfold dE fOk
  rw [hl, ← hx]
  split_ifs with h1 h2
  · exact ⟨fun h => ⟨h1.1, h1.2, by vjl_lia, by vjl_lia⟩, fun h => by vjl_lia⟩
  · exact ⟨fun h => ⟨h1.1, h1.2, by vjl_lia, by vjl_lia⟩, fun h => by vjl_lia⟩
  · exact ⟨fun h => by vjl_lia, fun h => absurd ⟨h.1, h.2.1⟩ h1⟩

theorem tab_at (xs dt : List Int) (f : Int → Int)
    (h : ∀ k : Nat, (k : Int) < 256 → xs⟦(k : Int) + 1⟧ = f dt⟦(k : Int) + 1⟧) (q : Int) (h0 : 0 ≤ q) (h1 : q < 256) :
    xs⟦q + 1⟧ = f dt⟦q + 1⟧ := by
  have := h q.toNat (by vjl_lia)
  rwa [show ((q.toNat : Nat) : Int) = q by vjl_lia] at this

theorem dD_bound (g : Int) (h0 : 0 ≤ g) (h : g < 2 ^ 32) : 0 ≤ dD g ∧ dD g < 2 ^ 57 := by
  unfold dD
  have := Int.emod_nonneg g (show (32 : Int) ≠ 0 by norm_num)
  have := Int.emod_lt_of_pos g (show (0 : Int) < 32 by norm_num)
  have := Int.emod_nonneg (g / 1024) (show (32 : Int) ≠ 0 by norm_num)
  have := Int.emod_lt_of_pos (g / 1024) (show (0 : Int) < 32 by norm_num)
  constructor <;> vjl_lia

theorem fuseF_eq (e : Int) (dd ee dt : List Int) (t : Int) (hD : DPrep dd ee dt) :
    fuseF e dd ee t = fuseE e dt t := by
  unfold fuseF fuseE
  by_cases h32 : e % 32 = 0
  · rw [if_pos h32, if_pos h32]
  · rw [if_neg h32, if_neg h32]
    have hl1 : 1 ≤ e % 32 := by have := Int.emod_nonneg e (show (32 : Int) ≠ 0 by norm_num); vjl_lia
    by_cases hlen : e / 256 % 4 = 1
    · rw [if_pos hlen, if_neg (len_ne256 e hlen), if_pos hlen]
      have hk0 : 0 ≤ t / 2 ^ (e % 32).toNat / 2 ^ (e / 1024 % 32).toNat % 256 := Int.emod_nonneg _ (by norm_num)
      have hk1 : t / 2 ^ (e % 32).toNat / 2 ^ (e / 1024 % 32).toNat % 256 < 256 := Int.emod_lt_of_pos _ (by norm_num)
      have hx0 : 0 ≤ e / 1024 % 32 := Int.emod_nonneg _ (by norm_num)
      have hg : fG dt e t = dt⟦t / 2 ^ (e % 32).toNat / 2 ^ (e / 1024 % 32).toNat % 256 + 1⟧ := by
        unfold fG
        rw [show (e % 32 + e / 1024 % 32).toNat = (e % 32).toNat + (e / 1024 % 32).toNat by vjl_lia, pow_add,
          ← Int.ediv_ediv_of_nonneg (by positivity)]
      rw [tab_at ee dt dE hD.ee_eq _ hk0 hk1, tab_at dd dt dD hD.dd_eq _ hk0 hk1, ← hg]
      have hok := dE_ok e (fG dt e t) (e % 32) (e / 1024 % 32) rfl rfl hl1
      by_cases hf : fOk e (fG dt e t)
      · rw [if_pos (hok.2 hf), if_pos hf]
        unfold fLD dD
        ring
      · rw [if_neg (fun h => hf (hok.1 h)), if_neg hf]
    · rw [if_neg hlen]
      by_cases h256 : e / 256 % 256 = 0
      · rw [if_pos h256, if_pos h256]
      · rw [if_neg h256, if_neg h256, if_neg hlen]

theorem dprepb_of (dd ee dt : List Int) (hD : DPrep dd ee dt) (hdt : ∀ x ∈ dt, IntTy.u32.InRange x) :
    DPrepB dd ee :=
  ⟨hD.dd_len, hD.ee_len, fun k hk => by
    rw [hD.dd_eq k hk]
    have := u32_idx dt hdt ((k : Int) + 1) (by vjl_lia) (by have := hD.dt_len; vjl_lia)
    exact (dD_bound _ this.1 this.2).2⟩

theorem fast_of (tab fast dd ee dt : List Int) (hD : DPrep dd ee dt)
    (hf : ∀ t : Nat, t < 2048 → fast⟦(t : Int) + 1⟧ = fuseD tab dd ee t) :
    ∀ t : Nat, t < 2048 → fast⟦(t : Int) + 1⟧ = fuseU tab dt t := by
  intro t ht
  rw [hf t ht, fuseD, fuseU_eq, fuseF_eq _ dd ee dt _ hD]

theorem inflate_litcode!.proof : inflate_litcode!.Obligations := by
  vjl_auto2
  all_goals
    have hLn : ((lens.take n.toNat).length : Int) = n := length_take_toNat lens n pre₆ pre₇
  all_goals try (
    have hD : DPrep dd' ee' distab := ⟨dd_len, ee_len,
      dt_len, dd_eq, ee_eq⟩)
  all_goals first
    | exact fun l h1 h2 => by rw [inflate_counts!_post₂ l h1 h2]; have := hcount_le (lens.take n.toNat) l; constructor <;> vjl_lia
    | (have := startC_le_len (lens.take n.toNat) count' inflate_counts!_post₂; rw [inflate_sort!_post₁]; vjl_lia)
    | exact dprepb_of dd' ee' distab hD distab_elems
    | skip


  all_goals try (
    simp only [Obl]
    intro _
    exact ⟨mk_symtabs _ _ _ _ 0 11 (by rw [inflate_littab!_post₁, pre₁]; norm_num) inflate_littab!_post₃ inflate_counts!_post₁ inflate_counts!_post₂ (by rw [hLn, inflate_sort!_post₁]; vjl_lia) (by vjl_lia)
      (by rw [inflate_sort!_post₁]; vjl_lia) inflate_sort!_post₃, ⟨fun l h1 h2 => inflate_counts!_post₂ l (by vjl_lia) (by vjl_lia), inflate_sort!_post₄⟩, fast_of tab' fast' dd' ee' distab hD inflate_littab!_post₄⟩)
  all_goals try (
    have hr2 : res = true := by with_reducible assumption
    simp only [Obl]
    intro _
    constructor <;> intro _ <;> first | exact of_decide_eq_true (inflate_usable_post.symm.trans hr2) | rfl | trivial)
  all_goals try (
    have hdt : dyn = true := by with_reducible assumption
    simp only [Obl]
    intro hd
    rw [hd] at hdt
    exact absurd hdt (by decide))
  all_goals try (
    have hr2 : ¬res = true := by with_reducible assumption
    simp only [Obl]
    intro _
    exact ⟨fun h => absurd h (by decide), fun hu => absurd (inflate_usable_post.trans (decide_eq_true hu)) hr2⟩)
  all_goals try (
    have hdf : ¬dyn = true := by with_reducible assumption
    simp only [Obl]
    intro hd
    exact absurd hd hdf)

end Inflate
