/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import IsometryBacktrack.Invariants

set_option autoImplicit false

open Vjl Vjl.Logic


namespace IsometryBacktrack.PS

open IsoMath

theorem i64_iff (x : Int) : I64 x ↔ IntTy.i64.min ≤ x ∧ x ≤ IntTy.i64.max := Iff.rfl

theorem flat_idx (n k i L : Int) (hL : L = n * n) (hLr : L ≤ IntTy.i64.max) (h1 : 1 ≤ k) (h2 : k ≤ n)
    (_h3 : 1 ≤ i) (h4 : i ≤ n) : 0 ≤ (k - 1) * n ∧ (k - 1) * n + i ≤ L := by
  subst hL; constructor <;> vjl_arith

theorem map_snoc {α : Type} (f : Int → α) (i : Int) (h : 0 ≤ i) :
    (irange 1 i).map f ++ [f (i + 1)] = (irange 1 (i + 1)).map f := by
  rw [Vjl.irange_snoc (a := 1) (b := i) (by lia), List.map_append]; rfl

theorem map_irange_zero {α : Type} (f : Int → α) : (irange 1 0).map f = [] := by simp [irange]

theorem dotL_zero (u v : List Int) : dotL u v 0 = 0 := by simp [dotL, irange]

theorem dotL_succ (u v : List Int) (j : Int) (h : 0 ≤ j) :
    dotL u v (j + 1) = dotL u v j + u⟦j + 1⟧ * v⟦j + 1⟧ := by
  unfold dotL; rw [sum_irange_snoc _ (by lia)]

theorem lsumP_self (A : List Int) (n : Int) (x : List Int) (k : Int) : lsumP A n x k k = 0 := by
  simp [lsumP, irange]

theorem lsumP_succ (A : List Int) (n : Int) (x : List Int) (k i : Int) (h : k ≤ i) :
    lsumP A n x k (i + 1) = lsumP A n x k i + A⟦(k - 1) * n + (i + 1)⟧ * x⟦i + 1⟧ := by
  unfold lsumP; rw [sum_irange_snoc _ (by lia)]

theorem tg_zero (x : List Int) (G : List (List Int)) (c : Int) : tg x G 0 c = 0 := by simp [tg, irange]

theorem tg_succ (x : List Int) (G : List (List Int)) (a c : Int) (h : 0 ≤ a) :
    tg x G (a + 1) c = tg x G a c + x⟦a + 1⟧ * G⟦a + 1⟧⟦c⟧ := by
  unfold tg; rw [sum_irange_snoc _ (by lia)]


theorem _root_.IsometryBacktrack.zero_vector.proof : IsometryBacktrack.zero_vector.Obligations := by
  vjl_auto2
  case «zero_vector.loop1.inv.loop1.3» =>
    subst_vars; rw [show (i + 1).toNat = i.toNat + 1 by vjl_lia, List.replicate_succ']
  case «zero_vector.loop1.post(v)» => subst_vars; congr 1; vjl_lia

theorem _root_.IsometryBacktrack.pivot.proof : IsometryBacktrack.pivot.Obligations := by
  vjl_auto2
  case «pivot.entry.post(1)» => simp [Obl, piv, ‹k = 0›]
  case «pivot.entry.post(A,k,n)» => simp [Obl, piv, ‹¬k = 0›]
  all_goals
    have := flat_idx n k k A.length pre₃ A_len.2 (by vjl_lia) pre₂ (by vjl_lia) pre₂
    oarith

theorem _root_.IsometryBacktrack.level_sum.proof : IsometryBacktrack.level_sum.Obligations := by
  vjl_auto2 [lsumP_self, lsumP_succ]
  case «level_sum.loop1.post(s)» => subst_vars; unfold lsum; congr 1; vjl_lia
  all_goals
    have := flat_idx n k (i + 1) A.length pre₃ A_len.2 pre₁ pre₂ (by vjl_lia) (by vjl_lia)
  case «level_sum.loop1.overflow.mul(A,k,n)» => exact (pre₅ (i + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).1
  case «level_sum.loop1.overflow.add(s,A,k)» =>
    have := (pre₅ (i + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).2
    rwa [lsumP_succ A n st k i inv₁, ← inv₃] at this
  all_goals oarith

theorem tdiv_facts (K s : Int) (hK : 0 ≤ K) (hs : 1 ≤ s) :
    K.tdiv s = K / s ∧ 0 ≤ K / s ∧ K / s ≤ K ∧ (s + K / s).tdiv 2 = (s + K / s) / 2 := by
  refine ⟨Int.tdiv_eq_ediv_of_nonneg hK, Int.ediv_nonneg hK (by lia), Int.ediv_le_self s hK,
    Int.tdiv_eq_ediv_of_nonneg (by have := Int.ediv_nonneg hK (show 0 ≤ s by lia); lia)⟩

theorem _root_.IsometryBacktrack.isqrt.proof : IsometryBacktrack.isqrt.Obligations := by
  vjl_auto2
  case «isqrt.entry.post(0)» =>
    simp only [Obl]; unfold Int.sqrt; rw [Int.toNat_of_nonpos ‹K ≤ 0›]; rfl
  case «isqrt.entry.inv.loop1.3» => simp only [Obl]; vjl_arith
  case «isqrt.loop1.post(s)» =>
    exact isqrt_eq_sqrt K s (by vjl_lia) (isqrt_stop K s (by vjl_lia) (by vjl_lia) ‹_›) (by grind)
  case «isqrt.loop1.inv.loop1.1» => exact isqrt_pos K s (by vjl_lia) (by vjl_lia)
  case «isqrt.loop1.inv.loop1.3» => have := isqrt_step K s (by vjl_lia) (by vjl_lia); simp only [Obl]; grind
  case «isqrt.loop1.div(K,s)» | «isqrt.loop1.overflow.add(s,K)» | «isqrt.loop1.div(s,K)» =>
    obtain ⟨e1, h1, h2, e2⟩ := tdiv_facts K s (by vjl_lia) inv₁
    simp only [Obl, e1, e2, i64_iff] at *
    vjl_lia

theorem _root_.IsometryBacktrack.slice_vector.proof : IsometryBacktrack.slice_vector.Obligations := by
  vjl_auto2
  case «slice_vector.entry.inv.loop1.3» => exact (map_irange_zero _).symm
  case «slice_vector.loop1.inv.loop1.3» => subst_vars; exact map_snoc (fun i => st⟦offset + i⟧) i inv₁
  case «slice_vector.loop1.post(v)» => subst_vars; congr 2; vjl_lia

theorem _root_.IsometryBacktrack.dot.proof : IsometryBacktrack.dot.Obligations := by
  vjl_auto2 [dotL_zero, dotL_succ]
  case «dot.loop1.overflow.mul(u,j,v)» => exact (pre₄ (j + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).1
  case «dot.loop1.overflow.add(s,u,j)» =>
    have := (pre₄ (j + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).2
    rwa [dotL_succ u v j inv₁, ← inv₃] at this

theorem _root_.IsometryBacktrack.times_gram.proof : IsometryBacktrack.times_gram.Obligations := by
  vjl_auto2
  case «times_gram.entry.inv.loop1.acc» => intro c _; subst_vars; rw [idx_replicate_zero, tg_zero]
  case «times_gram.loop1.post(y)» =>
    refine list_ext_idx (by simp only [timesG, List.length_map, length_irange]; vjl_lia) fun c h1 h2 => ?_
    unfold timesG
    rw [idx_map_irange _ h1 (by vjl_lia), acc c (mem_irange.mpr ⟨h1, by vjl_lia⟩),
      show a = n by vjl_lia]
  case «times_gram.loop2.bounds.G[a]» => have := pre₃.1; oarith
  case «times_gram.loop2.bounds.G[c]» => have := pre₃.2 a (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩); oarith
  case «times_gram.loop2.overflow.mul(x,a,G)» =>
    exact (pre₄ a (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩) (c + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).1
  case «times_gram.loop2.overflow.add(y,c,x)» =>
    have := (pre₄ a (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩) (c + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).2
    have e := acc (c + 1)
      (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
    rw [ite_eq_right (by vjl_lia)] at e
    rw [e]
    have e2 := tg_succ x G (a - 1) (c + 1) (by vjl_lia)
    rw [show a - 1 + 1 = a by vjl_lia] at e2
    rwa [← e2]
  case «times_gram.loop2.inv.loop2.acc» =>
    intro c' hc'
    rw [mem_irange] at hc'
    have acc := acc
    rw [idx_iset (by vjl_lia) (by vjl_lia) hc'.1]
    split_ifs with h1 h2 h2
    · subst h1
      rw [acc (c + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩), ite_eq_right (by vjl_lia)]
      have := tg_succ x G (a - 1) (c + 1) (by vjl_lia)
      rw [show a - 1 + 1 = a by vjl_lia] at this
      rw [this]
    · vjl_lia
    · rw [acc c' (mem_irange.mpr hc'), ite_eq_left (by vjl_lia)]
    · rw [acc c' (mem_irange.mpr hc'), ite_eq_right (by vjl_lia)]

theorem rows_step (n p L : Int) (hn : 1 ≤ n) (h1 : (p - n) % n = 0) (h2 : (L - n) % n = 0) (hp : p < L)
    (hnp : n ≤ p) : p + n ≤ L ∧ (p + n - n) % n = 0 ∧ (p + n - n) / n = (p - n) / n + 1 ∧
      n * ((p - n) / n + 1) = p ∧ (p - n) / n < (L - n) / n := by
  obtain ⟨q, hq⟩ : ∃ q, p - n = n * q := ⟨(p - n) / n, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h1)).symm⟩
  obtain ⟨c, hc⟩ : ∃ c, L - n = n * c := ⟨(L - n) / n, (Int.mul_ediv_cancel' (Int.dvd_of_emod_eq_zero h2)).symm⟩
  have hq' : (p - n) / n = q := by rw [hq, Int.mul_ediv_cancel_left _ (by lia)]
  have e : p + n - n = n * (q + 1) := by rw [mul_add]; lia
  have hqc : q < c := by vjl_arith
  have hq0 : 0 ≤ q := by vjl_arith
  refine ⟨by vjl_arith, by rw [e, Int.mul_emod_right], by rw [e, Int.mul_ediv_cancel_left _ (by lia), hq'],
    by rw [hq', mul_add]; lia, by rwa [hq', hc, Int.mul_ediv_cancel_left _ (by lia)]⟩

theorem _root_.IsometryBacktrack.rows_of.proof : IsometryBacktrack.rows_of.Obligations := by
  vjl_auto2
  case «rows_of.entry.inv.loop1.3» => simp [Obl]
  case «rows_of.entry.inv.loop1.4» => simp [Obl, irange]
  case «rows_of.loop1.post(rows)» => subst_vars; unfold foundL; congr 3; vjl_lia
  all_goals obtain ⟨h1, h2, h3, h4, h5⟩ := rows_step n p st.length pre₁ inv₃ pre₃ ‹_› inv₁
  case «rows_of.loop1.inv.loop1.4» =>
    subst_vars
    rw [h3, ← map_snoc _ _ (Int.ediv_nonneg (by vjl_lia) (by vjl_lia))]
    unfold chunk
    rw [h4]
  case «rows_of.loop1.overflow(rows)» =>
    subst_vars
    rw [length_map_irange _ (Int.ediv_nonneg (by vjl_lia) (by vjl_lia))]
    exact (h5.trans_le pre₅).trans_le (by decide)
  all_goals oarith

theorem _root_.IsometryBacktrack.gram_images.proof : IsometryBacktrack.gram_images.Obligations := by
  vjl_auto2
  case «gram_images.entry.inv.loop1.3» => simp [Obl]
  case «gram_images.loop1.pre.times_gram.2» =>
    exact (pre₃ _ (Vjl.idx_mem (by vjl_lia) (by vjl_lia))).1
  case «gram_images.loop1.pre.times_gram.4» =>
    exact (pre₃ _ (Vjl.idx_mem (by vjl_lia) (by vjl_lia))).2
  case «gram_images.loop1.overflow(vgs)» =>
    subst_vars
    apply lt_of_lt_of_le (b := shortVectorLimit) _ (by decide)
    simp
    vjl_lia
  case «gram_images.loop1.inv.loop1.3» => subst_vars; rw [take_succ_idx vecs p inv₁ ‹_›, List.map_append]; rfl
  case «gram_images.loop1.post(vgs)» => subst_vars; rw [show p.toNat = vecs.length by vjl_lia, List.take_length]

theorem _root_.IsometryBacktrack.norms_of.proof : IsometryBacktrack.norms_of.Obligations := by
  vjl_auto2
  case «norms_of.entry.inv.loop1.3» => exact (map_irange_zero _).symm
  case «norms_of.loop1.pre.dot.4» =>
    exact (pre₃
      (p + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).2.2
  case «norms_of.loop1.overflow(norms)» =>
    subst_vars
    rw [length_map_irange _ inv₁]
    exact (‹p < ↑vecs.length›.trans_le pre₄).trans_le (by decide)
  case «norms_of.loop1.inv.loop1.3» => subst_vars; exact map_snoc _ p inv₁
  case «norms_of.loop1.post(norms)» => subst_vars; congr 2; vjl_lia

theorem unit_set (n i : Int) (h0 : 0 ≤ i) (h1 : i < n) :
    (List.replicate n.toNat (0 : Int))⟦i + 1 ↦ 1⟧ = unitL n (i + 1) := by
  refine list_ext_idx (by simp [unitL]) fun c h1 h2 => ?_
  simp only [List.length_set, List.length_replicate] at h2
  rw [idx_iset (by lia) (by simp; lia) h1, idx_replicate_zero, unitL,
    idx_map_irange _ h1 (by lia)]

theorem _root_.IsometryBacktrack.unit_vectors.proof : IsometryBacktrack.unit_vectors.Obligations := by
  vjl_auto2
  case «unit_vectors.entry.inv.loop1.3» => exact (map_irange_zero _).symm
  case «unit_vectors.loop1.inv.loop1.3» => subst_vars; rw [unit_set n i inv₁ ‹_›]; exact map_snoc _ i inv₁
  case «unit_vectors.loop1.post(units)» => subst_vars; unfold unitsL; congr 2; vjl_lia

theorem _root_.IsometryBacktrack.gather.proof : IsometryBacktrack.gather.Obligations := by
  vjl_auto2
  case «gather.entry.inv.loop1.3» => exact (map_irange_zero _).symm
  case «gather.loop1.bounds.choice[i]» => have := pre₂.1; oarith
  case «gather.loop1.bounds.vecs[choice,i]» =>
    have := pre₂.2 (i + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩); oarith
  case «gather.loop1.overflow(images)» => subst_vars; unfold gatherL; rw [length_map_irange _ inv₁]; oarith
  case «gather.loop1.inv.loop1.3» => subst_vars; exact map_snoc _ i inv₁
  case «gather.loop1.post(images)» => subst_vars; unfold gatherL; congr 2; vjl_lia

theorem _root_.IsometryBacktrack.append_row.proof : IsometryBacktrack.append_row.Obligations := by
  vjl_auto2
  case «append_row.entry.inv.loop1.3» => simp [Obl]
  case «append_row.loop1.inv.loop1.3» => subst_vars; rw [take_succ_idx X i inv₁ ‹_›]
  case «append_row.loop1.post(Z,v)» => subst_vars; rw [show i.toNat = X.length by vjl_lia, List.take_length]

theorem cntP_zero (vgs : List (List Int)) (norms : List Int) (images : List (List Int)) (m : Int)
    (row : List Int) (target n : Int) : cntP vgs norms images m row target n 0 = 0 := by
  simp [cntP, irange]

theorem cntP_pos (vgs : List (List Int)) (norms : List Int) (images : List (List Int)) (m : Int)
    (row : List Int) (target n P : Int) (h : 0 ≤ P) (h1 : norms⟦P + 1⟧ = target)
    (h2 : Agr vgs⟦P + 1⟧ images m row n) :
    cntP vgs norms images m row target n (P + 1) = cntP vgs norms images m row target n P + 1 := by
  unfold cntP; rw [sum_irange_snoc _ (by lia), ite_eq_left ⟨h1, h2⟩]

theorem cntP_neg (vgs : List (List Int)) (norms : List Int) (images : List (List Int)) (m : Int)
    (row : List Int) (target n P : Int) (h : 0 ≤ P) (h1 : ¬(norms⟦P + 1⟧ = target ∧ Agr vgs⟦P + 1⟧ images m row n)) :
    cntP vgs norms images m row target n (P + 1) = cntP vgs norms images m row target n P := by
  unfold cntP; rw [sum_irange_snoc _ (by lia), ite_eq_right h1]; simp

theorem _root_.IsometryBacktrack.count_matching.proof : IsometryBacktrack.count_matching.Obligations := by
  vjl_auto2 [cntP_zero]
  case «count_matching.loop1.bounds.vgs[p]» => have := pre.1; oarith
  case «count_matching.loop1.pre.agrees» => exact pre.2 (p + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
  case «count_matching.loop1.inv.loop1.3» =>
    rw [cntP_pos _ _ _ _ _ _ _ _ inv₁ ‹_› (agrees_post.mp (by simp_all))]; simp only [Obl]; vjl_lia
  case «count_matching.loop1.inv.loop1.2.3» =>
    rw [cntP_neg _ _ _ _ _ _ _ _ inv₁ fun h => by have := agrees_post.mpr h.2; simp_all]; simp only [Obl]; vjl_lia
  case «count_matching.loop1.inv.loop1.3.3» =>
    rw [cntP_neg _ _ _ _ _ _ _ _ inv₁ fun h => ‹¬norms⟦p + 1⟧ = target› h.1]; simp only [Obl]; vjl_lia
  case «count_matching.loop1.post(count)» => subst_vars; unfold cntL; congr 1; vjl_lia

theorem Agr_zero (vg : List Int) (images : List (List Int)) (row : List Int) (n : Int) : Agr vg images 0 row n := by
  intro t ht; rw [mem_irange] at ht; lia

theorem Agr_succ (vg : List Int) (images : List (List Int)) (row : List Int) (n t : Int)
    (h1 : Agr vg images t row n) (h2 : dotL vg images⟦t + 1⟧ n = row⟦t + 1⟧) : Agr vg images (t + 1) row n := by
  intro t' ht'
  rw [mem_irange] at ht'
  by_cases e : t' = t + 1
  · subst e; exact h2
  · exact h1 t' (mem_irange.mpr ⟨ht'.1, by lia⟩)

theorem _root_.IsometryBacktrack.agrees.proof : IsometryBacktrack.agrees.Obligations := by
  vjl_auto2
  case «agrees.entry.inv.loop1.3» => exact Agr_zero vg images row n
  all_goals obtain ⟨hm0, hmi, hmr, hn0, hnv, hall⟩ := pre
  case «agrees.loop1.pre.dot.3» => exact (hall (t + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).1
  case «agrees.loop1.pre.dot.4» => exact (hall (t + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).2
  case «agrees.loop1.post(false)» =>
    simp only [Obl, Bool.false_eq_true, false_iff]
    intro h
    exact ‹res ≠ row⟦t + 1⟧› (dot_post ▸ h (t + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩))
  case «agrees.loop1.inv.loop1.3» =>
    exact Agr_succ vg images row n t inv₃ (dot_post ▸ (not_not.mp ‹¬res ≠ row⟦t + 1⟧›))
  case «agrees.loop1.post(true)» => simp only [Obl, true_iff]; rwa [show m = t by vjl_lia]
  all_goals oarith

theorem _root_.IsometryBacktrack.fits.proof : IsometryBacktrack.fits.Obligations := by
  vjl_auto2
  all_goals obtain ⟨hl0, hall⟩ := pre
  case «fits.loop1.pre.count_matching» => exact (hall (j + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).2.2.2.2
  case «fits.loop1.post(false)» =>
    simp only [Obl, Bool.false_eq_true, false_iff]
    intro h
    exact ‹res ≠ fp⟦level + 1⟧⟦j + 1⟧› (count_matching_post ▸ h (j + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩))
  case «fits.loop1.inv.loop1.3» =>
    have inv := inv₃
    have hr := count_matching_post
    intro j' hj'
    rw [mem_irange] at hj'
    by_cases e : j' = j + 1
    · subst e; rw [← hr]; exact not_not.mp ‹¬res ≠ fp⟦level + 1⟧⟦j + 1⟧›
    · exact inv j' (mem_irange.mpr ⟨hj'.1, by vjl_lia⟩)
  case «fits.loop1.post(true)» =>
    have inv := inv₃
    simp only [Obl, true_iff]
    intro j' hj'
    rw [mem_irange] at hj'
    exact inv j' (mem_irange.mpr ⟨hj'.1, by vjl_lia⟩)
  all_goals obtain ⟨hj, hjj, hlev, hlevj, -⟩ := hall (j + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
  all_goals oarith

theorem _root_.IsometryBacktrack.level_counts.proof : IsometryBacktrack.level_counts.Obligations := by
  vjl_auto2
  all_goals obtain ⟨hl0, hn0, hrows, hall⟩ := pre₁
  case «level_counts.entry.inv.loop1.3» => subst_vars; simp; vjl_lia
  case «level_counts.entry.inv.loop1.4» =>
    intro c hc; subst_vars; rw [idx_replicate_zero, ite_eq_right (by vjl_lia)]
  case «level_counts.loop1.bounds.GL[j]» => have := hrows.1; oarith
  case «level_counts.loop1.bounds.GL[j].2» => have := hrows.2 (j + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩); oarith
  case «level_counts.loop1.pre.count_matching» => exact hall (j + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
  case «level_counts.loop1.inv.loop1.4» =>
    intro c hc
    rw [mem_irange] at hc
    rw [idx_iset (by vjl_lia) (by vjl_lia) hc.1]
    split_ifs with h1 h2 h2
    · subst h1; exact count_matching_post
    · vjl_lia
    · rw [inv₄ c (mem_irange.mpr hc), ite_eq_left (by vjl_lia)]
    · rw [inv₄ c (mem_irange.mpr hc), ite_eq_right (by vjl_lia)]
  case «level_counts.loop1.post(counts)» =>
    refine list_ext_idx (by simp only [lcountL, List.length_map, length_irange]; vjl_lia) fun c h1 h2 => ?_
    unfold lcountL
    rw [idx_map_irange _ h1 (by vjl_lia), inv₄ c (mem_irange.mpr ⟨h1, by vjl_lia⟩)]
    by_cases h : level < c
    · rw [ite_eq_left ⟨h, by vjl_lia⟩, ite_eq_left h]
    · rw [ite_eq_right (by vjl_lia), ite_eq_right h]
  case «level_counts.entry.pre.zero_vector.1» => exact hn0

theorem map_snoc0 {α : Type} (f : Int → α) (l : Int) (h : 0 ≤ l) :
    (irange 0 (l - 1)).map f ++ [f l] = (irange 0 (l + 1 - 1)).map f := by
  rw [show l + 1 - 1 = l - 1 + 1 by lia, Vjl.irange_snoc (a := 0) (b := l - 1) (by lia), List.map_append,
    show l - 1 + 1 = l by lia]; rfl

theorem _root_.IsometryBacktrack.fingerprint.proof : IsometryBacktrack.fingerprint.Obligations := by
  vjl_auto2
  case «fingerprint.entry.inv.loop1.3» => simp [Obl, irange]
  case «fingerprint.loop1.pre.level_counts.1» =>
    exact pre₃ level (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
  case «fingerprint.loop1.inv.loop1.3» => subst_vars; exact map_snoc0 _ level inv₁
  case «fingerprint.loop1.post(fp)» => subst_vars; congr 2; vjl_lia

theorem _root_.IsometryBacktrack.verify.proof : IsometryBacktrack.verify.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  all_goals have hU := pre₂
  all_goals have hL := pre₄
  all_goals have hall := pre₅
  case «verify.loop1.bounds.U[i]» => have := hU.1; oarith
  case «verify.loop1.pre.times_gram.2» => exact hU.2 (i + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
  case «verify.loop1.pre.times_gram.4» => exact (hall (i + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).1
  case «verify.loop1.inv.loop2.6» => rwa [show i + 1 - 1 = i by vjl_lia]
  case «verify.loop1.post(true)» =>
    obtain rfl : i = n := by vjl_lia
    simp only [Obl, true_iff]
    exact inv₃
  case «verify.loop2.bounds.U[l]» => have := hU.1; oarith
  case «verify.loop2.pre.dot.2» => subst_vars; simp only [Obl, timesG, List.length_map, length_irange]; vjl_lia
  case «verify.loop2.pre.dot.3» => exact hU.2 (l + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
  case «verify.loop2.pre.dot.4» =>
    subst_vars; exact (hall i (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)).2 (l + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
  case «verify.loop2.bounds.GL[i]» => have := hL.1; oarith
  case «verify.loop2.bounds.GL[l]» => have := hL.2 i (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩); oarith
  case «verify.loop2.post(false)» =>
    have hr := dot_post
    have hne := ‹res ≠ GL⟦i⟧⟦l + 1⟧›
    rw [inv₅] at hr
    simp only [Obl, Bool.false_eq_true, false_iff]
    intro h
    exact hne (hr.trans (h i (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩) (l + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)))
  case «verify.loop2.inv.loop2.7» =>
    have hr := dot_post
    have heq := not_not.mp ‹¬res ≠ GL⟦i⟧⟦l + 1⟧›
    have inv := inv₇
    intro l' hl'
    rw [mem_irange] at hl'
    by_cases e : l' = l + 1
    · subst e; rw [← hr]; exact heq
    · exact inv l' (mem_irange.mpr ⟨hl'.1, by vjl_lia⟩)
  case «verify.loop2.inv.loop1.3» =>
    have inv1 := inv₆
    have inv2 := inv₇
    rw [inv₅] at inv2
    intro i' hi'
    rw [mem_irange] at hi'
    by_cases e : i' = i
    · subst e
      intro l' hl'
      rw [mem_irange] at hl'
      exact inv2 l' (mem_irange.mpr ⟨hl'.1, by vjl_lia⟩)
    · exact inv1 i' (mem_irange.mpr ⟨hi'.1, by vjl_lia⟩)
  all_goals vjl_close2

end IsometryBacktrack.PS
