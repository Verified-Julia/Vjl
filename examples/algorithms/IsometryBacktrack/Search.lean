/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import IsometryBacktrack.Invariants

set_option autoImplicit false

open Vjl Vjl.Logic
namespace IsometryBacktrack.PQ
open IsoMath

theorem agOK_of {vecs vgs : List (List Int)} {norms : List Int} {GL fp : List (List Int)} {n : Int}
    (hctx : SCtx vecs vgs norms GL fp n) (images : List (List Int)) (m : Int) (row : List Int) (hm0 : 0 ≤ m)
    (himg : ImgOK vecs images m) (hrow : m ≤ row.length) (p : Int) (hp : p ∈ irange 1 vgs.length) :
    AgOK vgs⟦p⟧ images m row n := by
  obtain ⟨hn, -, -, -, -, -, X, Y, hX, hY, hXY, hbx, hby⟩ := hctx
  have hv := hby p hp
  refine ⟨hm0, himg.1, hrow, by lia, hv.1, fun t ht => ?_⟩
  obtain ⟨q, hq, he⟩ := himg.2 t ht
  rw [he]
  have hw := hbx q hq
  exact ⟨hw.1, dotOK_of _ _ n Y X hv hw (by rw [mul_comm Y X]; exact hXY)⟩

theorem imgOK_gather (vecs : List (List Int)) (c : List Int) (m : Int) (hm : 0 ≤ m)
    (hc : ChoiceOK c vecs.length m) : ImgOK vecs (gatherL vecs c m) m := by
  refine ⟨by unfold gatherL; rw [length_map_irange _ hm], fun t ht => ⟨c⟦t⟧, ?_, ?_⟩⟩
  · have := hc.2 t ht; rw [mem_irange]; exact this
  · have ht' := mem_irange.mp ht; unfold gatherL; rw [idx_map_irange _ ht'.1 ht'.2]

theorem imgOK_snoc (vecs images : List (List Int)) (m p : Int) (himg : ImgOK vecs images m)
    (hlen : (images.length : Int) = m) (hp : p ∈ irange 1 vecs.length) :
    ImgOK vecs (images ++ [vecs⟦p⟧]) (m + 1) := by
  refine ⟨by simp; lia, fun t ht => ?_⟩
  have ht' := mem_irange.mp ht
  by_cases h : t ≤ m
  · rw [idx_append_left _ _ _ ht'.1 (by lia)]; exact himg.2 t (mem_irange.mpr ⟨ht'.1, h⟩)
  · refine ⟨p, hp, ?_⟩
    rw [idx_append_right _ _ _ (by lia), show t - (images.length : Int) = 1 by lia]; rfl

theorem fitsOK_of {vecs vgs : List (List Int)} {norms : List Int} {GL fp : List (List Int)} {n : Int}
    (hctx : SCtx vecs vgs norms GL fp n) (images : List (List Int)) (level : Int) (hl0 : 0 ≤ level)
    (hln : level ≤ n) (himg : ImgOK vecs images level) : FitsOK vgs norms images level GL fp n := by
  have hc := hctx
  obtain ⟨hn, hl1, hl2, hrows, hfp, hfpr, -⟩ := hc
  refine ⟨hl0, fun j hj => ?_⟩
  have hj' := mem_irange.mp hj
  have hr := hrows.2 j (mem_irange.mpr ⟨by lia, hj'.2⟩)
  have hf := hfpr (level + 1) (mem_irange.mpr ⟨by lia, by lia⟩)
  refine ⟨by have := hrows.1; lia, by lia, hfp.trans' (by lia), by lia, by lia,
    fun q hq => agOK_of hctx images level _ hl0 himg (by lia) q ?_⟩
  rw [mem_irange] at hq ⊢; lia

theorem acc_iff {a b c : Prop} {r1 r : Bool} {_ : Decidable (r = true)} (ha : a) (hA : r1 = true ↔ b)
    (h1 : ¬¬r1 = true) (hF : r = true ↔ c) : (decide (r = true) = true ↔ a ∧ b ∧ c) := by
  rw [decide_eq_true_iff, hF]
  exact ⟨fun h => ⟨ha, hA.mp (not_not.mp h1), h⟩, fun h => h.2.2⟩

theorem _root_.IsometryBacktrack.acceptable.proof : IsometryBacktrack.acceptable.Obligations := by
  vjl_auto2
  case «acceptable.entry.bounds.GL[level]» =>
    obtain ⟨-, -, -, hrows, -⟩ := pre₁
    exact ⟨pre₂, by have := hrows.1; vjl_lia⟩
  case «acceptable.entry.bounds.GL[level].2» =>
    obtain ⟨-, -, -, hrows, -⟩ := pre₁
    exact ⟨‹1 ≤ level›, by have := hrows.2 level (mem_irange.mpr ⟨‹_›, pre₃⟩); vjl_lia⟩
  case «acceptable.entry.post(false)» =>
    simp only [Obl, Bool.false_eq_true, false_iff]
    exact fun h => ‹norms⟦p⟧ ≠ GL⟦level⟧⟦level⟧› h.1
  case «acceptable.entry.bounds.vgs[p]» =>
    obtain ⟨-, -, hl2, -⟩ := pre₁
    exact ⟨‹1 ≤ p›, by vjl_lia⟩
  case «acceptable.entry.pre.agrees» =>
    subst_vars
    obtain ⟨-, -, hl2, hrows, -⟩ := ‹SCtx vecs vgs norms GL fp n›
    have hr := hrows.2 level (mem_irange.mpr ⟨‹_›, pre₃⟩)
    exact agOK_of pre₁ _ _ _ (by vjl_lia) (imgOK_gather _ _ _ (by vjl_lia) pre₆) (by vjl_lia) p
      (mem_irange.mpr ⟨‹_›, by vjl_lia⟩)
  case «acceptable.entry.post(false).2» =>
    subst_vars
    simp only [Obl, Bool.false_eq_true, false_iff]
    exact fun h => ‹¬_ = true› (agrees_post.mpr h.2.1)
  case «acceptable.entry.bounds.vecs[p]» =>
    obtain ⟨-, hl1, hl2, -⟩ := pre₁
    exact ⟨‹1 ≤ p›, by vjl_lia⟩
  case «acceptable.entry.pre.fits» =>
    subst_vars
    obtain ⟨-, hl1, hl2, -⟩ := ‹SCtx vecs vgs norms GL fp n›
    have hg := imgOK_gather vecs choice (level - 1) (by vjl_lia) pre₆
    have := imgOK_snoc vecs _ (level - 1) p hg
      (by unfold gatherL; rw [length_map_irange _ (by vjl_lia)]) (mem_irange.mpr ⟨‹_›, by vjl_lia⟩)
    rw [show level - 1 + 1 = level by vjl_lia] at this
    exact fitsOK_of pre₁ _ level (by vjl_lia) pre₃ this
  case «acceptable.entry.post(res)» =>
    subst_vars
    simp only [Obl, AccP]
    apply acc_iff (not_not.mp ‹_›) <;> assumption
  case «acceptable.entry.pre.append_row» =>
    subst_vars
    unfold gatherL
    rw [length_map_irange _ (by vjl_lia)]
    vjl_lia

theorem gatherL_congr (vecs : List (List Int)) (c c' : List Int) (m : Int)
    (h : ∀ i ∈ irange 1 m, c⟦i⟧ = c'⟦i⟧) : gatherL vecs c m = gatherL vecs c' m := by
  unfold gatherL; exact List.map_congr_left fun i hi => by rw [h i hi]

section Good

variable {vecs vgs : List (List Int)} {norms : List Int} {GL fp : List (List Int)} {n : Int}

theorem goodC_congr {c c' : List Int} {m : Int} (h : ∀ i ∈ irange 1 m, c⟦i⟧ = c'⟦i⟧)
    (hg : GoodC vecs vgs norms GL fp n c m) : GoodC vecs vgs norms GL fp n c' m := by
  intro i hi
  have hi' := mem_irange.mp hi
  rw [← h i hi, ← gatherL_congr vecs c c' (i - 1) fun t ht => h t (by rw [mem_irange] at ht ⊢; lia)]
  exact hg i hi

theorem goodC_mono {c : List Int} {m m' : Int} (hm : m' ≤ m) (hg : GoodC vecs vgs norms GL fp n c m) :
    GoodC vecs vgs norms GL fp n c m' := fun i hi => hg i (by rw [mem_irange] at hi ⊢; lia)

theorem goodC_set {c : List Int} {l p m : Int} (hm : m = l) (hl : 1 ≤ l) (hlen : l ≤ c.length)
    (hg : GoodC vecs vgs norms GL fp n c (l - 1)) (hp1 : 1 ≤ p) (hp2 : p ≤ norms.length)
    (hacc : AccP vecs vgs norms GL fp n (gatherL vecs c (l - 1)) l p) :
    GoodC vecs vgs norms GL fp n c⟦l ↦ p⟧ m := by
  rw [hm]
  have hpre : ∀ i ∈ irange 1 (l - 1), c⟦i⟧ = c⟦l ↦ p⟧⟦i⟧ := fun i hi => by
    have := mem_irange.mp hi; rw [idx_iset_ne hl this.1 (by lia)]
  intro i hi
  have hi' := mem_irange.mp hi
  by_cases h : i ≤ l - 1
  · exact goodC_congr hpre hg i (mem_irange.mpr ⟨hi'.1, h⟩)
  · obtain rfl : i = l := by lia
    rw [idx_iset_self hl hlen, ← gatherL_congr vecs c _ (i - 1) hpre]
    exact ⟨hp1, hp2, hacc⟩

theorem pi_ge {c π : List Int} {l p : Int} (hgood : GoodC vecs vgs norms GL fp n π n) (hl : 1 ≤ l)
    (hln : l ≤ n) (hpre : ∀ t ∈ irange 1 (l - 1), π⟦t⟧ = c⟦t⟧) (hne : ¬Explored c π l)
    (skip : ∀ q ∈ irange (c⟦l⟧ + 1) (p - 1),
      ¬AccP vecs vgs norms GL fp n (gatherL vecs c (l - 1)) l q) : p ≤ π⟦l⟧ := by
  by_contra hlt
  by_cases hc : π⟦l⟧ ≤ c⟦l⟧
  · exact hne ⟨l, mem_irange.mpr ⟨hl, le_refl _⟩, hpre, by lia⟩
  · have hg := (hgood l (mem_irange.mpr ⟨hl, hln⟩)).2.2
    rw [gatherL_congr vecs π c (l - 1) hpre] at hg
    exact skip _ (mem_irange.mpr ⟨by lia, by lia⟩) hg

end Good


theorem posV_eq (c : List Int) (nv l : Int) :
    posV c nv l = Sm c (nv + 2) c.length (l - 1) + (c⟦l⟧ + 1) * (nv + 2) ^ ((c.length : Int) - l).toNat := rfl

theorem sm_snoc (c : List Int) (B L m : Int) (h : 0 ≤ m) :
    Sm c B L (m + 1) = Sm c B L m + c⟦m + 1⟧ * B ^ (L - (m + 1)).toNat := by
  unfold Sm; rw [sum_irange_snoc _ (by lia)]

theorem sm_congr (c c' : List Int) (B L m : Int) (h : ∀ i ∈ irange 1 m, c⟦i⟧ = c'⟦i⟧) :
    Sm c B L m = Sm c' B L m := by
  unfold Sm; congr 1; exact List.map_congr_left fun i hi => by rw [h i hi]

theorem sm_neg (c : List Int) (B L m : Int) (h : m < 1) : Sm c B L m = 0 := by
  unfold Sm; rw [Vjl.irange_empty h]; rfl

theorem pow_step (B L m : Int) (h : m < L) : B ^ (L - m).toNat = B * B ^ (L - (m + 1)).toNat := by
  rw [show (L - m).toNat = (L - (m + 1)).toNat + 1 by lia, pow_succ, mul_comm]

theorem sm_bound (c : List Int) (B L : Int) (hB : 1 ≤ B) (N : ℕ) (hm : (N : Int) ≤ L)
    (hc : ∀ i ∈ irange 1 N, 0 ≤ c⟦i⟧ ∧ c⟦i⟧ ≤ B - 1) : Sm c B L N + B ^ (L - N).toNat ≤ B ^ L.toNat := by
  induction N with
  | zero => simp [Sm, irange]
  | succ N ih =>
    have ih' := ih (by lia) fun i hi => hc i (by rw [mem_irange] at hi ⊢; lia)
    rw [Nat.cast_succ, sm_snoc _ _ _ _ (by lia)]
    rw [pow_step B L N (by lia)] at ih'
    have hP : 0 ≤ B ^ (L - (N + 1)).toNat := pow_nonneg (by lia) _
    have hcN := hc (N + 1) (by rw [mem_irange]; lia)
    have := mul_le_mul_of_nonneg_right hcN.2 hP
    grind

theorem posV_lt (c : List Int) (nv l : Int) (hnv : 0 ≤ nv) (hl : 1 ≤ l) (hlL : l ≤ c.length)
    (hc : ∀ i ∈ irange 1 l, 0 ≤ c⟦i⟧ ∧ c⟦i⟧ ≤ nv) : posV c nv l < (nv + 2) ^ (c.length : Int).toNat := by
  rw [posV_eq]
  obtain ⟨N, hN⟩ : ∃ N : ℕ, l - 1 = N := ⟨(l - 1).toNat, by lia⟩
  have hb := sm_bound c (nv + 2) c.length (by lia) N (by lia)
    fun i hi => by have := hc i (by rw [mem_irange] at hi ⊢; lia); lia
  rw [← hN, pow_step _ _ (l - 1) (by lia), show l - 1 + 1 = l by lia] at hb
  have hP : 0 < (nv + 2) ^ ((c.length : Int) - l).toNat := pow_pos (by lia) _
  have hcl := hc l (mem_irange.mpr ⟨hl, le_refl _⟩)
  have := mul_le_mul_of_nonneg_right (show c⟦l⟧ + 1 ≤ nv + 1 by lia) hP.le
  rw [hN] at hb ⊢
  grind

theorem meas_lt {X old new : Int} {x : ℕ} (h1 : old < X) (h2 : old < new) :
    Measure.Lt [0, (X - new).toNat] [0, (X - old).toNat, x] := by
  simp only [Measure.Lt, Measure.maxLength, measure_lt_cons, measure_lt_nil, List.length_cons, List.length_nil]
  exact ⟨by norm_num, Or.inr ⟨trivial, Or.inl ((Int.toNat_lt_toNat (by lia)).mpr (by lia))⟩⟩

set_option maxRecDepth 2000000 in
theorem _root_.IsometryBacktrack.search.proof : IsometryBacktrack.search.Obligations := by
  vjl_auto2
  case «search.entry.pre.zero_vector.1» => have := pre₁.1; vjl_lia
  case «search.entry.inv.loop1.hi» => exact pre₁.1
  case «search.entry.inv.loop1.len» =>
    subst_vars; have := pre₁.1; simp; vjl_lia
  case «search.entry.inv.loop1.good» => intro i hi; rw [mem_irange] at hi; vjl_lia
  case «search.entry.inv.loop1.curr» => subst_vars; exact fun _ => by rw [idx_replicate_zero]; vjl_lia
  case «search.entry.inv.loop1.zeros» => subst_vars; intro i _; exact idx_replicate_zero _ _
  case «search.entry.inv.loop1.done» =>
    subst_vars
    intro π hg
    refine ⟨le_refl _, fun ⟨i, hi, _, h⟩ => ?_⟩
    obtain rfl : i = 1 := by rw [mem_irange] at hi; vjl_lia
    have := (hg 1 (mem_irange.mpr ⟨le_refl _, pre₁.1⟩)).1
    rw [idx_replicate_zero] at h
    exact absurd h (by vjl_lia)
  case «search.loop1.post().1» => exact fun _ π hg => ‹¬1 ≤ level› (done π hg).1
  case «search.loop2.pre.acceptable.6» =>
    refine ⟨by vjl_lia, fun i hi => ?_⟩
    obtain ⟨c1, c2, -⟩ := good i hi
    obtain ⟨-, hl1, hl2, -⟩ := ctx
    vjl_lia
  case «search.loop2.inv.loop2.skip» =>
    intro q hq
    have hq' := mem_irange.mp hq
    by_cases h : q ≤ p - 1
    · exact skip q (mem_irange.mpr ⟨hq'.1, h⟩)
    · obtain rfl : q = p := by vjl_lia
      exact fun hacc => ‹¬_ = true› (acceptable_post.mpr hacc)
  case «search.loop2.pre.gather.2» =>
    refine ⟨by rw [List.length_set]; vjl_lia, fun i hi => ?_⟩
    have hi' := mem_irange.mp hi
    obtain ⟨-, hl1, hl2, -⟩ := ctx
    by_cases h : i = level
    · rw [h, idx_iset_self lev (by vjl_lia)]; have := curr lev; vjl_lia
    · rw [idx_iset_ne lev hi'.1 h]
      obtain ⟨c1, c2, -⟩ := good i (mem_irange.mpr ⟨hi'.1, by vjl_lia⟩); vjl_lia
  case «search.loop2.post(res).1» =>
    subst_vars
    intro h
    simp only [gatherL, List.map_eq_nil_iff] at h
    have := congrArg List.length h
    simp only [length_irange, List.length_nil] at this
    vjl_lia
  case «search.loop2.post(res).2» =>
    subst_vars
    have c0 := (curr lev).1
    refine fun _ => ⟨_, goodC_set rfl lev (by vjl_lia) good (by vjl_lia) (by vjl_lia)
      (acceptable_post.mp (not_not.mp ‹_›)), rfl⟩
  case «search.loop2.inv.loop1.good» =>
    have c0 := (curr lev).1
    exact goodC_set (by vjl_lia) lev (by vjl_lia) good (by vjl_lia) (by vjl_lia) (acceptable_post.mp (not_not.mp ‹_›))
  case «search.loop2.inv.loop1.done» =>
    intro π hg
    refine ⟨by vjl_lia, fun ⟨i, hmem, hpre, h⟩ => ?_⟩
    have hi' := mem_irange.mp hmem
    have hdn := (done π hg).2
    by_cases h1 : i ≤ level
    · have hpre' : ∀ t ∈ irange 1 (i - 1), π⟦t⟧ = choice⟦t⟧ := fun t ht => by
        have := mem_irange.mp ht
        rw [hpre t ht, idx_iset_ne lev this.1 (by vjl_lia)]
      by_cases h2 : i = level
      · rw [h2] at h hpre'
        rw [idx_iset_self lev (by vjl_lia)] at h
        have := pi_ge hg lev hi hpre' hdn skip
        exact absurd h (by vjl_lia)
      · rw [idx_iset_ne lev hi'.1 h2] at h
        exact hdn ⟨i, mem_irange.mpr ⟨hi'.1, h1⟩, hpre', by vjl_lia⟩
    · obtain rfl : i = level + 1 := by vjl_lia
      rw [idx_iset_ne lev hi'.1 (by vjl_lia), zeros _ (mem_irange.mpr ⟨le_refl _, by vjl_lia⟩)] at h
      have := (hg (level + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).1
      exact absurd h (by vjl_lia)
  case «search.loop2.measure.loop1» =>
    have hc : ∀ i ∈ irange 1 level, 0 ≤ choice⟦i⟧ ∧ choice⟦i⟧ ≤ nv := fun i hi => by
      have hi' := mem_irange.mp hi
      by_cases h : i = level
      · subst h; exact curr lev
      · obtain ⟨c1, c2, -⟩ := good i (mem_irange.mpr ⟨hi'.1, by vjl_lia⟩); vjl_lia
    have hold := posV_lt choice nv level (by vjl_lia) lev (by vjl_lia) hc
    rw [len] at hold
    apply meas_lt hold
    have e := sm_snoc choice⟦level ↦ p⟧ (nv + 2) choice.length (level - 1) (sub_nonneg.mpr lev)
    rw [show level - 1 + 1 = level by vjl_lia] at e
    rw [posV_eq, posV_eq, List.length_set, show level + 1 - 1 = level by vjl_lia, e,
      idx_iset_self lev (by vjl_lia), idx_iset_ne lev (by vjl_lia) (by vjl_lia),
      zeros _ (mem_irange.mpr ⟨le_refl _, by vjl_lia⟩),
      sm_congr choice⟦level ↦ p⟧ choice _ _ _ fun i hi => by
        have := mem_irange.mp hi; rw [idx_iset_ne lev this.1 (by vjl_lia)],
      pow_step _ _ level (by vjl_lia)]
    have hP : 0 < (nv + 2) ^ ((choice.length : Int) - (level + 1)).toNat := pow_pos (by vjl_lia) _
    have := mul_le_mul_of_nonneg_right (show choice⟦level⟧ + 1 ≤ p by vjl_lia)
      (mul_nonneg (show (0 : Int) ≤ nv + 2 by vjl_lia) hP.le)
    grind
  case «search.loop2.inv.loop1.4.good» =>
    refine goodC_congr (fun i hi => ?_) (goodC_mono (by vjl_lia) good)
    have := mem_irange.mp hi; rw [idx_iset_ne lev this.1 (by vjl_lia)]
  case «search.loop2.inv.loop1.4.curr» =>
    intro h
    rw [idx_iset_ne lev h (by vjl_lia)]
    obtain ⟨c1, c2, -⟩ := good (level - 1) (mem_irange.mpr ⟨h, le_refl _⟩); vjl_lia
  case «search.loop2.inv.loop1.4.done» =>
    have hp : p = nv + 1 := by vjl_lia
    have key : ∀ π, GoodC vecs vgs norms GL fp n π n →
        (∀ t ∈ irange 1 (level - 1), π⟦t⟧ = choice⟦t⟧) → False := fun π hg hpre => by
      have := pi_ge hg lev hi hpre (done π hg).2 skip
      have := (hg level (mem_irange.mpr ⟨lev, hi⟩)).2.1
      exact absurd hp (by vjl_lia)
    intro π hg
    by_cases h1 : 1 ≤ level - 1
    · refine ⟨h1, fun ⟨i, hi, hpre, h⟩ => ?_⟩
      have hi' := mem_irange.mp hi
      have hpre' : ∀ t ∈ irange 1 (i - 1), π⟦t⟧ = choice⟦t⟧ := fun t ht => by
        have := mem_irange.mp ht
        rw [hpre t ht, idx_iset_ne lev this.1 (by vjl_lia)]
      rw [idx_iset_ne lev hi'.1 (by vjl_lia)] at h
      rcases h with h | ⟨rfl, h⟩
      · exact (done π hg).2 ⟨i, mem_irange.mpr ⟨hi'.1, by vjl_lia⟩, hpre', Or.inl h⟩
      · refine key π hg fun t ht => ?_
        have := mem_irange.mp ht
        by_cases h3 : t = level - 1
        · rw [h3]; exact h
        · exact hpre' t (mem_irange.mpr ⟨this.1, by vjl_lia⟩)
    · exact (key π hg fun t ht => by rw [mem_irange] at ht; vjl_lia).elim
  case «search.loop2.measure.loop1.4» =>
    have hc : ∀ i ∈ irange 1 level, 0 ≤ choice⟦i⟧ ∧ choice⟦i⟧ ≤ nv := fun i hi => by
      have hi' := mem_irange.mp hi
      by_cases h : i = level
      · subst h; exact curr lev
      · obtain ⟨c1, c2, -⟩ := good i (mem_irange.mpr ⟨hi'.1, by vjl_lia⟩); vjl_lia
    have hold := posV_lt choice nv level (by vjl_lia) lev (by vjl_lia) hc
    rw [len] at hold
    apply meas_lt hold
    rw [posV_eq, posV_eq, List.length_set]
    by_cases h1 : level = 1
    · subst h1
      have h0 : choice⟦(1 : Int) ↦ 0⟧⟦1 - 1⟧ = 0 := by
        have : 0 < choice.length := by vjl_lia
        unfold idx iset; simp [this]
      rw [sm_neg _ _ _ _ (by vjl_lia), sm_neg _ _ _ _ (by vjl_lia), h0, show (1 : Int) - 1 = 0 by rfl]
      have hP : 0 < (nv + 2) ^ ((choice.length : Int) - 1).toNat := pow_pos (by vjl_lia) _
      rw [pow_step _ _ 0 (by vjl_lia)]
      have := mul_le_mul_of_nonneg_right (show choice⟦1⟧ + 1 ≤ nv + 1 by have := hc 1 (by simp); vjl_lia) hP.le
      simp only [zero_add] at *
      grind
    · have e := sm_snoc choice (nv + 2) choice.length (level - 1 - 1) (by vjl_lia)
      rw [show level - 1 - 1 + 1 = level - 1 by vjl_lia] at e
      rw [e, idx_iset_ne lev (by vjl_lia) (by vjl_lia),
        sm_congr choice⟦level ↦ 0⟧ choice _ _ _ fun i hi => by
          have := mem_irange.mp hi; rw [idx_iset_ne lev this.1 (by vjl_lia)],
        pow_step _ _ (level - 1) (by vjl_lia), show level - 1 + 1 = level by vjl_lia]
      have hP : 0 < (nv + 2) ^ ((choice.length : Int) - level).toNat := pow_pos (by vjl_lia) _
      have := mul_le_mul_of_nonneg_right (show choice⟦level⟧ + 1 ≤ nv + 1 by have := curr lev; vjl_lia) hP.le
      grind

end IsometryBacktrack.PQ
