import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem hcount_nonneg (L : List Int) (l : Int) : 0 ≤ hcount L l := by
  rw [← rank_full L L.length l le_rfl]; exact rank_nonneg _ _ _

theorem sort_bound (L C : List Int) (hC : ∀ l, 0 ≤ l → l ≤ 15 → C⟦l + 1⟧ = hcount L l) (l : Nat) (h1 : 1 ≤ l)
    (h15 : l ≤ 15) : 0 ≤ startC C l ∧ startC C l + hcount L l ≤ L.length := by
  have e1 := startC_succ C l h1
  rw [hC _ (by vjl_lia) (by vjl_lia), startC_eq L C hC (l + 1) (by vjl_lia), startC_eq L C hC l (by vjl_lia)] at e1
  have := rsum_le L L.length (by vjl_lia) (l + 1 - 1)
  have := rsum_nonneg L L.length (l - 1)
  rw [startC_eq L C hC l (by vjl_lia)]
  vjl_lia

theorem start_mono (L C : List Int) (hC : ∀ l, 0 ≤ l → l ≤ 15 → C⟦l + 1⟧ = hcount L l) (a b : Nat) (h : a ≤ b)
    (hb : b ≤ 16) : startC C a ≤ startC C b := by
  rw [startC_eq L C hC a (by vjl_lia), startC_eq L C hC b hb]
  exact rsum_mono _ _ _ _ (by vjl_lia)

theorem sort_disjoint (L C : List Int) (hC : ∀ l, 0 ≤ l → l ≤ 15 → C⟦l + 1⟧ = hcount L l) (l l' : Nat)
    (h1 : 1 ≤ l) (h15 : l ≤ 15) (h1' : 1 ≤ l') (h15' : l' ≤ 15) (hne : l ≠ l') (j j' : Int) (hj : j < hcount L l)
    (hj' : j' < hcount L l') (hj0 : 0 ≤ j) (hj0' : 0 ≤ j') : startC C l + j ≠ startC C l' + j' := by
  have s1 := startC_succ C l h1
  have s2 := startC_succ C l' h1'
  rw [hC _ (by vjl_lia) (by vjl_lia)] at s1 s2
  rcases Nat.lt_or_gt_of_ne hne with h | h
  · have := start_mono L C hC (l + 1) l' (by vjl_lia) (by vjl_lia); vjl_lia
  · have := start_mono L C hC (l' + 1) l (by vjl_lia) (by vjl_lia); vjl_lia

theorem inflate_sort!.proof : inflate_sort!.Obligations := by
  vjl_auto2
  case «inflate_sort!.entry.inv.loop1.offs_eq» =>
    intro k hk
    have hlen : (offs.length : Int) = 16 := by assumption
    rcases (show k = 0 ∨ k = 1 by vjl_lia) with rfl | rfl
    · rw [show ((0 : Nat) : Int) + 1 = 1 by rfl, idx_iset_ne (by vjl_lia) (by vjl_lia) (by decide),
        idx_iset_self (by vjl_lia) (by vjl_lia)]; rfl
    · rw [show ((1 : Nat) : Int) + 1 = 2 by rfl,
        idx_iset_self (by vjl_lia) (by simp only [iset, List.length_set]; vjl_lia)]; rfl
  case «inflate_sort!.loop1.overflow.add(offs,l,count)» =>
    have hL := length_take_toNat lens n (by vjl_lia) (by vjl_lia)
    have hl : offs⟦l + 1⟧ = startC count l.toNat := by
      have := offs_eq l.toNat (by vjl_lia); rwa [show ((l.toNat : Nat) : Int) = l by vjl_lia] at this
    have hb := sort_bound _ count pre₈ l.toNat (by vjl_lia) (by vjl_lia)
    have := hcount_nonneg (lens.take n.toNat) l
    rw [hl, pre₈ l (by vjl_lia) (by vjl_lia)]
    rw [show ((l.toNat : Nat) : Int) = l by vjl_lia] at hb
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_sort!.loop1.inv.loop1.offs_eq» =>
    intro k hk
    rw [idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia)]
    by_cases hkl : (k : Int) + 1 = l + 2
    · rw [if_pos hkl]
      have hl : offs⟦l + 1⟧ = startC count l.toNat := by
        have := offs_eq l.toNat (by vjl_lia); rwa [show ((l.toNat : Nat) : Int) = l by vjl_lia] at this
      rw [hl, show k = l.toNat + 1 by vjl_lia, startC_succ _ _ (by vjl_lia), show ((l.toNat : Nat) : Int) = l by vjl_lia]
    · rw [if_neg hkl]
      exact offs_eq k (by vjl_lia)
  case «inflate_sort!.loop1.inv.loop2.offs_eq» =>
    intro k h1 h15
    rw [rank_nonpos _ _ _ le_rfl, add_zero]
    exact offs_eq k (by vjl_lia)
  case «inflate_sort!.loop1.inv.loop2.placed» =>
    intro k h1 h15 j hj0 hj
    rw [rank_nonpos _ _ _ le_rfl] at hj
    vjl_lia
  case «inflate_sort!.loop1.inv.loop2.symbols» =>
    rw [sorted_def]; assumption
  case «inflate_sort!.loop2.overflow.add(offs,lens,s)» =>
    have hL := length_take_toNat lens n (by vjl_lia) (by vjl_lia)
    have hx := pre₇ (s + 1) (by vjl_lia) (by vjl_lia)
    obtain ⟨x, hxdef⟩ : ∃ x : Nat, lens⟦s + 1⟧ = x := ⟨lens⟦s + 1⟧.toNat, by vjl_lia⟩
    have hLx : (lens.take n.toNat)⟦s + 1⟧ = x := by rw [idx_take _ _ _ (by vjl_lia) (by vjl_lia), hxdef]
    have ho := offs_eq x (by vjl_lia) (by vjl_lia)
    have hb := sort_bound _ count pre₈ x (by vjl_lia) (by vjl_lia)
    have hr := rank_lt_count (lens.take n.toNat) s x low (by vjl_lia) hLx
    have hr0 := rank_nonneg (lens.take n.toNat) s x
    rw [hxdef, ho]
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_sort!.loop2.bounds.sorted[offs,lens,s]» =>
    have hL := length_take_toNat lens n (by vjl_lia) (by vjl_lia)
    have hx := pre₇ (s + 1) (by vjl_lia) (by vjl_lia)
    obtain ⟨x, hxdef⟩ : ∃ x : Nat, lens⟦s + 1⟧ = x := ⟨lens⟦s + 1⟧.toNat, by vjl_lia⟩
    have hLx : (lens.take n.toNat)⟦s + 1⟧ = x := by rw [idx_take _ _ _ (by vjl_lia) (by vjl_lia), hxdef]
    have ho := offs_eq x (by vjl_lia) (by vjl_lia)
    have hb := sort_bound _ count pre₈ x (by vjl_lia) (by vjl_lia)
    have hr := rank_lt_count (lens.take n.toNat) s x low (by vjl_lia) hLx
    have hr0 := rank_nonneg (lens.take n.toNat) s x
    rw [hxdef, ho]
    have : n ≤ (sorted.length : Int) := by rw [sorted_len]; assumption
    constructor <;> vjl_lia
  case «inflate_sort!.loop2.overflow.add(offs,lens,s).2» =>
    have hL := length_take_toNat lens n (by vjl_lia) (by vjl_lia)
    have hx := pre₇ (s + 1) (by vjl_lia) (by vjl_lia)
    obtain ⟨x, hxdef⟩ : ∃ x : Nat, lens⟦s + 1⟧ = x := ⟨lens⟦s + 1⟧.toNat, by vjl_lia⟩
    have hLx : (lens.take n.toNat)⟦s + 1⟧ = x := by rw [idx_take _ _ _ (by vjl_lia) (by vjl_lia), hxdef]
    have ho := offs_eq x (by vjl_lia) (by vjl_lia)
    have hb := sort_bound _ count pre₈ x (by vjl_lia) (by vjl_lia)
    have hr := rank_lt_count (lens.take n.toNat) s x low (by vjl_lia) hLx
    have hr0 := rank_nonneg (lens.take n.toNat) s x
    rw [hxdef, ho]
    exact i64_in (by vjl_lia) (by vjl_lia)
  case «inflate_sort!.loop2.inv.loop2.offs_eq» =>
    have hL := length_take_toNat lens n (by vjl_lia) (by vjl_lia)
    have hx := pre₇ (s + 1) (by vjl_lia) (by vjl_lia)
    obtain ⟨x, hxdef⟩ : ∃ x : Nat, lens⟦s + 1⟧ = x := ⟨lens⟦s + 1⟧.toNat, by vjl_lia⟩
    have hLx : (lens.take n.toNat)⟦s + 1⟧ = x := by rw [idx_take _ _ _ (by vjl_lia) (by vjl_lia), hxdef]
    have ho := offs_eq x (by vjl_lia) (by vjl_lia)
    have hb := sort_bound _ count pre₈ x (by vjl_lia) (by vjl_lia)
    have hr := rank_lt_count (lens.take n.toNat) s x low (by vjl_lia) hLx
    have hr0 := rank_nonneg (lens.take n.toNat) s x
    intro l h1 h15
    rw [hxdef, idx_iset (by vjl_lia) (by vjl_lia) (by vjl_lia), rank_succ _ _ _ low, hL, hLx]
    by_cases hlx : l = x
    · subst hlx
      rw [if_pos rfl, ho, if_pos ⟨by vjl_lia, rfl⟩]
      ring
    · rw [if_neg (by vjl_lia), offs_eq l h1 h15, if_neg (by vjl_lia)]
      ring
  case «inflate_sort!.loop2.inv.loop2.placed» =>
    have hL := length_take_toNat lens n (by vjl_lia) (by vjl_lia)
    have hx := pre₇ (s + 1) (by vjl_lia) (by vjl_lia)
    obtain ⟨x, hxdef⟩ : ∃ x : Nat, lens⟦s + 1⟧ = x := ⟨lens⟦s + 1⟧.toNat, by vjl_lia⟩
    have hLx : (lens.take n.toNat)⟦s + 1⟧ = x := by rw [idx_take _ _ _ (by vjl_lia) (by vjl_lia), hxdef]
    have ho := offs_eq x (by vjl_lia) (by vjl_lia)
    have hb := sort_bound _ count pre₈ x (by vjl_lia) (by vjl_lia)
    have hr := rank_lt_count (lens.take n.toNat) s x low (by vjl_lia) hLx
    have hr0 := rank_nonneg (lens.take n.toNat) s x
    have hsl : n ≤ (sorted.length : Int) := by rw [sorted_len]; assumption
    intro l h1 h15 j hj0 hj
    rw [rank_succ _ _ _ low, hL, hLx] at hj
    by_cases hcase : l = x ∧ j = hrank (lens.take n.toNat) s x
    · obtain ⟨rfl, rfl⟩ := hcase
      refine ⟨s, low, by vjl_lia, hLx, rfl, ?_⟩
      rw [hxdef, ho, idx_iset_self (by vjl_lia) (by vjl_lia)]
    · have hj' : j < hrank (lens.take n.toNat) s l := by
        by_cases hlx : l = x
        · subst hlx; rw [if_pos ⟨by vjl_lia, rfl⟩] at hj; vjl_lia
        · rw [if_neg (by vjl_lia)] at hj; vjl_lia
      obtain ⟨t, t0, t1, t2, t3, t4⟩ := placed l h1 h15 j hj0 hj'
      refine ⟨t, t0, by vjl_lia, t2, t3, ?_⟩
      have hbl := sort_bound _ count pre₈ l h1 h15
      have hm := rank_mono (lens.take n.toNat) s (lens.take n.toNat).length l low (by vjl_lia)
      rw [rank_full _ _ _ le_rfl] at hm
      have hne : startC count l + j + 1 ≠ startC count x + hrank (lens.take n.toNat) s x + 1 := by
        by_cases hlx : l = x
        · subst hlx; vjl_lia
        · have := sort_disjoint _ count pre₈ l x h1 h15 (by vjl_lia) (by vjl_lia) hlx j (hrank (lens.take n.toNat) s x)
            (by vjl_lia) hr hj0 hr0
          vjl_lia
      rw [hxdef, ho, idx_iset_ne (by vjl_lia) (by vjl_lia) hne, t4]
  case «inflate_sort!.loop2.inv.loop2.symbols» =>
    intro y hy
    unfold iset at hy
    rcases List.mem_or_eq_of_mem_set hy with h | h
    · exact symbols y h
    · subst h; constructor <;> vjl_lia
  case «inflate_sort!.loop2.inv.loop2.2.offs_eq» =>
    have hL := length_take_toNat lens n (by vjl_lia) (by vjl_lia)
    have hx := pre₇ (s + 1) (by vjl_lia) (by vjl_lia)
    have hLx : (lens.take n.toNat)⟦s + 1⟧ = 0 := by rw [idx_take _ _ _ (by vjl_lia) (by vjl_lia)]; vjl_lia
    intro l h1 h15
    rw [offs_eq l h1 h15, rank_succ _ _ _ low, if_neg (by vjl_lia)]
    ring
  case «inflate_sort!.loop2.inv.loop2.2.placed» =>
    have hL := length_take_toNat lens n (by vjl_lia) (by vjl_lia)
    have hx := pre₇ (s + 1) (by vjl_lia) (by vjl_lia)
    have hLx : (lens.take n.toNat)⟦s + 1⟧ = 0 := by rw [idx_take _ _ _ (by vjl_lia) (by vjl_lia)]; vjl_lia
    intro l h1 h15 j hj0 hj
    rw [rank_succ _ _ _ low, if_neg (by vjl_lia)] at hj
    obtain ⟨t, t0, t1, t2, t3, t4⟩ := placed l h1 h15 j hj0 (by vjl_lia)
    exact ⟨t, t0, by vjl_lia, t2, t3, t4⟩
  case «inflate_sort!.loop2.post().4» =>
    have hL := length_take_toNat lens n (by vjl_lia) (by vjl_lia)
    intro l h1 h15 j hj0 hj
    have hs : s = (lens.take n.toNat).length := by vjl_lia
    obtain ⟨t, t0, t1, t2, t3, t4⟩ := placed l h1 h15 j hj0 (by rw [hs, rank_full _ _ _ le_rfl]; exact hj)
    simp only
    rw [t4]
    exact ⟨t0, by vjl_lia, t2, t3⟩

end Inflate
