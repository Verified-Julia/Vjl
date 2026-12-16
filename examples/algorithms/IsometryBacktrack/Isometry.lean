/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import IsometryBacktrack.Enumeration
import IsometryBacktrack.Search

open IsometryBacktrack.Specs renaming det → specDet
open IsometryBacktrack.Specs renaming gram_ok → specGramOk
open IsometryBacktrack.Specs.gram_ok renaming d → specGramOkDefined
open IsometryBacktrack.Specs renaming isometric → specIsometric
open IsometryBacktrack.Specs renaming leading → specLeading
open IsometryBacktrack.Specs renaming transform → specTransform

open Vjl Vjl.Logic
set_option autoImplicit false
namespace IsometryBacktrack
open IsoMath Matrix
open PB PQ PS


theorem idx_fin {α : Type} [Inhabited α] (N : ℕ) (f : ℤ → α) (a : Fin N) :
    ((irange 1 (N : ℤ)).map f)⟦(a : ℤ) + 1⟧ = f ((a : ℤ) + 1) :=
  idx_map_irange _ (by lia) (by lia)

theorem tg_fin (u : List Int) (G : List (List Int)) (N : ℕ) (c : ℤ) :
    tg u G N c = ∑ a : Fin N, u⟦(a : ℤ) + 1⟧ * G⟦(a : ℤ) + 1⟧⟦c⟧ := by
  unfold tg; rw [sum_irange]

theorem dotL_fin (u w : List Int) (N : ℕ) : dotL u w N = ∑ c : Fin N, u⟦(c : ℤ) + 1⟧ * w⟦(c : ℤ) + 1⟧ := by
  unfold dotL; rw [sum_irange]

theorem vecOf_timesG (u : List Int) (G : List (List Int)) (N : ℕ) :
    vecOf (timesG u G N) N = vecOf u N ᵥ* toM G N := by
  ext c
  simp only [vecOf, timesG]
  rw [idx_fin, tg_fin]
  simp [Matrix.vecMul, dotProduct, toM, ent]; rfl

theorem bil (u w : List Int) (G : List (List Int)) (N : ℕ) :
    dotL (timesG u G N) w N = vecOf u N ⬝ᵥ toM G N *ᵥ vecOf w N := by
  rw [Matrix.dotProduct_mulVec, ← vecOf_timesG, dotL_fin]; rfl

theorem bil_symm (u w : List Int) (G : List (List Int)) (N : ℕ) (hs : (toM G N)ᵀ = toM G N) :
    dotL (timesG u G N) w N = dotL (timesG w G N) u N := by
  rw [bil, bil, form_symm _ hs]

theorem length_timesG (u : List Int) (G : List (List Int)) (N : ℕ) : (timesG u G N).length = N := by
  have := length_map_irange (n := N) (fun c => tg u G N c) (by lia); unfold timesG; lia

theorem eq_of_vecOf (u w : List Int) (N : ℕ) (hu : u.length = N) (hw : w.length = N)
    (h : vecOf u N = vecOf w N) : u = w := by
  refine List.ext_getElem (by rw [hu, hw]) fun k h1 h2 => ?_
  have := congrFun h ⟨k, hu ▸ h1⟩
  simp only [vecOf] at this
  rwa [idx_succ_getElem _ h1, idx_succ_getElem _ h2] at this

theorem vecOf_ofFn (N : ℕ) (f : Fin N → ℤ) : vecOf (List.ofFn f) N = f := by
  ext a; simp only [vecOf]; rw [idx_succ_getElem _ (by simp)]; simp

theorem ent_transform (U G : List (List Int)) (N : ℕ) (a l : Fin N) :
    ent (specTransform U G N) a l = dotL (timesG U⟦(a : ℤ) + 1⟧ G N) U⟦(l : ℤ) + 1⟧ N := by
  show toM (specTransform U G N) N a l = _
  rw [toM_transform, bil, Matrix.dotProduct_mulVec]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.vecMul]
  rfl

theorem sq_iff_len (A : List (List Int)) (N : ℕ) :
    Sq A N ↔ A.length = N ∧ ∀ v ∈ A, v.length = N := by
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, fun v hv => ?_⟩
    obtain ⟨k, hk, rfl⟩ := List.getElem_of_mem hv
    have := h2 k (h1 ▸ hk); rwa [idx_succ_getElem _ hk] at this
  · rintro ⟨h1, h2⟩
    exact ⟨h1, fun a ha => by rw [idx_succ_getElem _ (h1 ▸ ha)]; exact h2 _ (List.getElem_mem _)⟩

theorem transform_of_ver (U GM GL : List (List Int)) (N : ℕ) (hL : Sq GL N)
    (h : VerP U GM GL N) : specTransform U GM N = GL :=
  eq_of_ent _ _ N (sq_transform _ _ _) hL fun a l ha hl => by
    rw [ent_transform U GM N ⟨a, ha⟩ ⟨l, hl⟩]
    exact h _ (mem_of_nat ha) _ (mem_of_nat hl)

theorem gram_nat {G : List (List Int)} {N : ℕ} {M : ℤ} (h : GramB G N M) : Gram G N := by
  simpa using h.gram

theorem ent_le_nat {G : List (List Int)} {N : ℕ} {M : ℤ} (h : GramB G N M) :
    ∀ a b, a < N → b < N → |ent G a b| ≤ M := by
  have := h.ent_le; simpa using this

theorem small_nat {G : List (List Int)} {N : ℕ} {M : ℤ} (h : GramB G N M) :
    2 * (N.factorial : ℤ) ^ 2 * M ^ (2 * N + 1) ≤ IntTy.i64.max := by
  have := h.small; simpa using this

theorem entG {G : List (List Int)} {N : ℕ} {M : ℤ} (h : GramB G N M) :
    ∀ a ∈ irange 1 (N : ℤ), ∀ c ∈ irange 1 (N : ℤ), |G⟦a⟧⟦c⟧| ≤ M := by
  intro a ha c hc
  obtain ⟨a, rfl, ha'⟩ := nat_of_mem ha
  obtain ⟨c, rfl, hc'⟩ := nat_of_mem hc
  exact ent_le_nat h a c (by exact_mod_cast ha') (by exact_mod_cast hc')

theorem diag_pos {G : List (List Int)} {N : ℕ} (h : Gram G N) (a : ℕ) (ha : a < N) : 0 < ent G a a := by
  have := h.pd (Pi.single ⟨a, ha⟩ 1) (by simp)
  simpa [toM, Matrix.mulVec, dotProduct, Pi.single_apply] using this

theorem gramB_of (A : List (List Int)) (N : ℕ) (hN : 1 ≤ N) (h : specGramOk A N) :
    ∃ M, 1 ≤ M ∧ (∀ a b, a < N → b < N → |ent A a b| ≤ M) ∧
      2 * (N.factorial : ℤ) ^ 2 * M ^ (2 * N + 1) ≤ IntTy.i64.max := by
  obtain ⟨M, -, hb, hs⟩ := small_max A N h.2.2.2
  have h0 := diag_pos (gram_of A N h) 0 (by vjl_lia)
  have h1 := hb 0 0 (by vjl_lia) (by vjl_lia)
  exact ⟨M, by rw [abs_of_pos h0] at h1; vjl_lia, hb, hs⟩


theorem gram_both (GL GM : List (List Int)) (h : isometry_backtrack.requires GL GM) (hN : 1 ≤ GL.length) :
    ∃ M, GramB GL GL.length M ∧ GramB GM GL.length M ∧ GM.length = GL.length := by
  obtain ⟨hlen, hgL, hgM⟩ := h
  obtain ⟨ML, hL1, hLb, hLs⟩ := gramB_of GL _ hN hgL
  obtain ⟨MM, hM1, hMb, hMs⟩ := gramB_of GM _ hN hgM
  have gL := gram_of GL _ hgL
  have gM := gram_of GM _ hgM
  have hmk : ∀ (A : List (List Int)) (MA : ℤ), Gram A GL.length → 1 ≤ MA →
      (∀ a b, a < GL.length → b < GL.length → |ent A a b| ≤ MA) →
      2 * (GL.length.factorial : ℤ) ^ 2 * max ML MM ^ (2 * GL.length + 1) ≤ IntTy.i64.max →
      MA ≤ max ML MM → GramB A GL.length (max ML MM) := fun A MA g h1 hb hs hle =>
    ⟨by vjl_lia, by simpa using g, by vjl_lia, fun a b ha hb' => le_trans (hb a b (by simpa using ha) (by simpa using hb'))
      hle, by simpa using hs⟩
  have hs : 2 * (GL.length.factorial : ℤ) ^ 2 * max ML MM ^ (2 * GL.length + 1) ≤ IntTy.i64.max := by
    rcases le_total ML MM with h | h
    · rw [max_eq_right h]; exact hMs
    · rw [max_eq_left h]; exact hLs
  exact ⟨max ML MM, hmk GL ML gL hL1 hLb hs (le_max_left _ _), hmk GM MM gM hM1 hMb hs (le_max_right _ _),
    by exact_mod_cast hlen⟩

theorem formL_T (G : List (List Int)) (v : List Int) (N : ℕ) :
    formL G v N = T (ent G) N (ext0 (vecOf v N)) 0 := by
  rw [formL, bil, form_eq, T_zero]

theorem ext0_vecOf (v : List Int) (N a : ℕ) (ha : a < N) : ext0 (vecOf v N) a = v⟦(a : ℤ) + 1⟧ := by
  simp [ext0, vecOf, ha]

theorem abs_le_sq (x : ℤ) : |x| ≤ x ^ 2 := by
  have := Int.le_self_sq |x|; rwa [sq_abs] at this

theorem short_bnd {G : List (List Int)} {N : ℕ} {M b : ℤ} (hG : GramB G N M) (hN : 1 ≤ N) (hb0 : 0 ≤ b)
    (hbM : b ≤ M) {v : List Int} (hv : Short G N b v) : Bnd (Qb N M) v N := by
  have g := gram_nat hG
  refine ⟨by rw [hv.1], fun j hj => ?_⟩
  obtain ⟨a, rfl, ha⟩ := nat_of_mem hj
  have ha' : a < N := by exact_mod_cast ha
  have hT : T (ent G) N (ext0 (vecOf v N)) 0 ≤ lead (ent G) 0 * b := by
    rw [lead_zero, one_mul, ← formL_T]; exact hv.2.2
  have h := coord_sq_le (ent G) N g.symm g.lead_pos M (ent_le_nat hG) _ b hb0 0 a
    (Nat.zero_le _) ha' hT
  rw [ext0_vecOf v N a ha'] at h
  have hM1 := hG.one
  have hp : (0 : ℤ) ≤ ((N - 1).factorial : ℤ) * M ^ (N - 1) := by vjl_arith
  have hQ : Qb N M = M * (((N - 1).factorial : ℤ) * M ^ (N - 1)) := by
    unfold Qb; obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by lia⟩; simp [pow_succ]; ring
  rw [hQ]
  exact le_trans (abs_le_sq _) (le_trans h (mul_le_mul_of_nonneg_right hbM hp))

theorem budget {G : List (List Int)} {N : ℕ} {M : ℤ} (hG : GramB G N M) (hN : 1 ≤ N) :
    0 ≤ Qb N M ∧ (N : ℤ) * (Qb N M * M) ≤ IntTy.i64.max ∧
      (N : ℤ) * (Qb N M * ((N : ℤ) * (Qb N M * M))) ≤ IntTy.i64.max ∧
      (N : ℤ) * ((N : ℤ) * (Qb N M * M) * 1) ≤ IntTy.i64.max := by
  have hs := small_nat hG
  have hM1 := hG.one
  have hF : (N : ℤ) * ((N - 1).factorial : ℤ) = (N.factorial : ℤ) := by
    exact_mod_cast Nat.mul_factorial_pred (by lia)
  have hF1 : (1 : ℤ) ≤ N.factorial := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero N)
  have hNF : (N : ℤ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have hP1 : M ^ (N + 1) ≤ M ^ (2 * N + 1) := pow_le_pow_right₀ hM1 (by lia)
  have hP0 : (1 : ℤ) ≤ M ^ (N + 1) := one_le_pow₀ hM1
  have hP2 : M ^ N * M ^ N * M = M ^ (2 * N + 1) := by ring
  have hP3 : M ^ N * M = M ^ (N + 1) := by ring
  unfold Qb
  refine ⟨by vjl_arith, ?_, ?_, ?_⟩
  · have : (N : ℤ) * (((N - 1).factorial : ℤ) * M ^ N * M) = N.factorial * M ^ (N + 1) := by
      rw [← hF, ← hP3]; ring
    rw [this]
    have hF2 : (N.factorial : ℤ) ≤ 2 * (N.factorial : ℤ) ^ 2 := by
      nlinarith [Int.le_self_sq (N.factorial : ℤ), sq_nonneg (N.factorial : ℤ)]
    exact (mul_le_mul hF2 hP1 (by lia) (by positivity)).trans hs
  · have : (N : ℤ) * (((N - 1).factorial : ℤ) * M ^ N * ((N : ℤ) * (((N - 1).factorial : ℤ) * M ^ N * M))) =
        (N.factorial : ℤ) ^ 2 * M ^ (2 * N + 1) := by rw [← hF, ← hP2]; ring
    rw [this]; grind
  · have : (N : ℤ) * ((N : ℤ) * (((N - 1).factorial : ℤ) * M ^ N * M) * 1) =
        (N : ℤ) * N.factorial * M ^ (N + 1) := by rw [← hF, ← hP3]; ring
    rw [this]
    have h1 : (N : ℤ) * N.factorial * M ^ (N + 1) ≤ (N.factorial : ℤ) ^ 2 * M ^ (2 * N + 1) := by
      have := mul_le_mul hNF hP1 (by lia) (by lia)
      vjl_arith
    grind

open Classical in
theorem cntL_eq (vs : List (List Int)) (G : List (List Int)) (N : ℕ) (imgs : List (List Int)) (m : ℤ)
    (r : List Int) (t : ℤ) :
    cntL (vs.map fun v => timesG v G N) ((irange 1 (vs.length : ℤ)).map fun p =>
      dotL (vs.map fun v => timesG v G N)⟦p⟧ vs⟦p⟧ N) imgs m r t N =
    (vs.map fun v => if formL G v N = t ∧ Agr (timesG v G N) imgs m r N then (1 : ℤ) else 0).sum := by
  unfold cntL cntP
  have hl : (((irange 1 (vs.length : ℤ)).map fun p => dotL (vs.map fun v => timesG v G N)⟦p⟧ vs⟦p⟧ N).length : ℤ)
      = vs.length := length_map_irange _ (by lia)
  rw [hl]
  refine (congrArg List.sum ?_).trans (congrArg List.sum (map_eachindex vs _))
  refine List.map_congr_left fun p hp => ?_
  rw [mem_irange] at hp
  rw [idx_map_irange _ hp.1 hp.2, idx_map _ hp.1 hp.2]
  rfl

theorem vecOf_unit (N : ℕ) (a : Fin N) : vecOf (unitL N ((a : ℤ) + 1)) N = Pi.single a 1 := by
  ext c
  simp only [vecOf, unitL]
  rw [idx_fin, Pi.single_apply]
  by_cases h : c = a
  · subst h; simp
  · rw [ite_eq_right (by intro e; exact h (Fin.ext (by lia))), ite_eq_right h]

theorem transport (U GM GL : List (List Int)) (N : ℕ) (hT : specTransform U GM N = GL) (w y w' : List Int)
    (hy : vecOf y N = vecOf w' N ᵥ* toM U N) :
    dotL (timesG (timesG w U N) GM N) y N = dotL (timesG w GL N) w' N := by
  have hM : toM U N * toM GM N * (toM U N)ᵀ = toM GL N := by rw [← toM_transform, hT]
  rw [bil, bil, vecOf_timesG, hy, form_transport, hM]

open Classical in
theorem count_transport (vL vM GL GM U : List (List Int)) (N : ℕ) (b : ℤ) (hL : SV GL N b vL)
    (hM : SV GM N b vM) (hT : specTransform U GM N = GL) (V : Matrix (Fin N) (Fin N) ℤ)
    (hUV : toM U N * V = 1) (hVU : V * toM U N = 1) (imgs : List (List Int)) (m : ℤ) (hm : m ≤ N)
    (himg : ∀ s ∈ irange 1 m, imgs⟦s⟧ = U⟦s⟧) (r : List Int) (t : ℤ) :
    (vL.map fun w => if formL GL w N = t ∧ Agr (timesG w GL N) (unitsL N) m r N then (1 : ℤ) else 0).sum =
      (vM.map fun y => if formL GM y N = t ∧ Agr (timesG y GM N) imgs m r N then (1 : ℤ) else 0).sum := by
  have tr := transport U GM GL N hT
  have fe : ∀ w : List Int, formL GM (timesG w U N) N = formL GL w N := fun w =>
    tr w _ w (vecOf_timesG _ _ _)
  have back : ∀ y : List Int, y.length = N → timesG (List.ofFn (vecOf y N ᵥ* V)) U N = y := fun y hy =>
    eq_of_vecOf _ _ N (length_timesG _ _ _) hy (by
      rw [vecOf_timesG, vecOf_ofFn, Matrix.vecMul_vecMul, hVU, Matrix.vecMul_one])
  rw [← List.sum_toFinset _ hL.2, ← List.sum_toFinset _ hM.2]
  refine Finset.sum_nbij' (fun w => timesG w U N) (fun y => List.ofFn (vecOf y N ᵥ* V)) ?_ ?_ ?_ ?_ ?_
  · intro w hw
    rw [List.mem_toFinset] at hw ⊢
    have hs := (hL.1 w).mp hw
    exact (hM.1 _).mpr ⟨by rw [length_timesG], by rw [fe]; exact hs.2.1, by rw [fe]; exact hs.2.2⟩
  · intro y hy
    rw [List.mem_toFinset] at hy ⊢
    have hs := (hM.1 y).mp hy
    have hb := back y (by exact_mod_cast hs.1)
    refine (hL.1 _).mpr ⟨by simp, ?_, ?_⟩ <;> rw [← fe, hb]
    · exact hs.2.1
    · exact hs.2.2
  · intro w hw
    rw [List.mem_toFinset] at hw
    have hs := (hL.1 w).mp hw
    exact eq_of_vecOf _ _ N (by simp) (by exact_mod_cast hs.1) (by
      rw [vecOf_ofFn, vecOf_timesG, Matrix.vecMul_vecMul, hUV, Matrix.vecMul_one])
  · intro y hy
    rw [List.mem_toFinset] at hy
    exact back y (by exact_mod_cast ((hM.1 y).mp hy).1)
  · intro w _
    refine if_congr (and_congr (by rw [fe]) ?_) rfl rfl
    refine forall₂_congr fun s hs => ?_
    have hs' := mem_irange.mp hs
    obtain ⟨a, rfl⟩ : ∃ a : ℕ, s = (a : ℤ) + 1 := ⟨(s - 1).toNat, by lia⟩
    have ha : a < N := by lia
    rw [himg _ hs, tr w _ (unitL N ((a : ℤ) + 1)) (by
        rw [vecOf_unit N ⟨a, ha⟩, Matrix.single_one_vecMul]; rfl),
      show (unitsL N)⟦(a : ℤ) + 1⟧ = unitL N ((a : ℤ) + 1) from idx_map_irange _ (by lia) (by lia)]

theorem idx_gather (vecs : List (List Int)) (c : List Int) (m t : ℤ) (h1 : 1 ≤ t) (h2 : t ≤ m) :
    (gatherL vecs c m)⟦t⟧ = vecs⟦c⟦t⟧⟧ := idx_map_irange _ h1 h2

theorem length_gather (vecs : List (List Int)) (c : List Int) (m : ℤ) (h : 0 ≤ m) :
    ((gatherL vecs c m).length : ℤ) = m := length_map_irange _ h

theorem rowval (U GM GL : List (List Int)) (N : ℕ) (hT : specTransform U GM N = GL) (i l : ℤ)
    (hi : i ∈ irange 1 (N : ℤ)) (hl : l ∈ irange 1 (N : ℤ)) :
    dotL (timesG U⟦i⟧ GM N) U⟦l⟧ N = GL⟦i⟧⟦l⟧ := by
  obtain ⟨a, rfl, ha⟩ := nat_of_mem hi
  obtain ⟨c, rfl, hc⟩ := nat_of_mem hl
  have := ent_transform U GM N ⟨a, by exact_mod_cast ha⟩ ⟨c, by exact_mod_cast hc⟩
  rw [hT] at this
  exact this.symm

theorem prog_vals {vs G : List (List Int)} {N : ℕ} {gs : List (List Int)} {ns : List Int}
    (hg : gs = vs.map fun v => timesG v G N)
    (hn : ns = (irange 1 (vs.length : ℤ)).map fun p => dotL gs⟦p⟧ vs⟦p⟧ N) :
    (ns.length : ℤ) = vs.length ∧ (gs.length : ℤ) = vs.length ∧
      ∀ p ∈ irange 1 (vs.length : ℤ), gs⟦p⟧ = timesG vs⟦p⟧ G N ∧ ns⟦p⟧ = dotL (timesG vs⟦p⟧ G N) vs⟦p⟧ N := by
  subst hg hn
  refine ⟨length_map_irange _ (by lia), by simp, fun p hp => ?_⟩
  rw [mem_irange] at hp
  rw [idx_map_irange _ hp.1 hp.2, idx_map _ hp.1 hp.2]
  exact ⟨rfl, rfl⟩

theorem good_ver (vM GM GL fp : List (List Int)) (gM : List (List Int)) (nM : List Int) (N : ℕ) (b : ℤ)
    (hgM : Gram GM N) (hgL : Gram GL N) (hM : SV GM N b vM)
    (hg : gM = vM.map fun v => timesG v GM N)
    (hn : nM = (irange 1 (vM.length : ℤ)).map fun p => dotL gM⟦p⟧ vM⟦p⟧ N)
    (π : List Int) (hπ : GoodC vM gM nM GL fp N π N) :
    VerP (gatherL vM π N) GM GL N ∧ Sq (gatherL vM π N) N := by
  obtain ⟨hnl, -, hv⟩ := prog_vals hg hn
  have hrow : ∀ i ∈ irange 1 (N : ℤ), 1 ≤ π⟦i⟧ ∧ π⟦i⟧ ≤ vM.length ∧ (gatherL vM π N)⟦i⟧ = vM⟦π⟦i⟧⟧ := by
    intro i hi
    have h := hπ i hi
    exact ⟨h.1, by lia, idx_gather _ _ _ _ (mem_irange.mp hi).1 (mem_irange.mp hi).2⟩
  have lower : ∀ i ∈ irange 1 (N : ℤ), ∀ l ∈ irange 1 i,
      dotL (timesG (gatherL vM π N)⟦i⟧ GM N) (gatherL vM π N)⟦l⟧ N = GL⟦i⟧⟦l⟧ := by
    intro i hi l hl
    have hi' := mem_irange.mp hi
    have hl' := mem_irange.mp hl
    obtain ⟨p1, p2, e⟩ := hrow i hi
    have hlN : l ∈ irange 1 (N : ℤ) := mem_irange.mpr ⟨hl'.1, by lia⟩
    obtain ⟨-, -, hacc, hagr, -⟩ := hπ i hi
    obtain ⟨hgv, hnv⟩ := hv _ (mem_irange.mpr ⟨p1, p2⟩)
    rw [e, (hrow l hlN).2.2]
    rcases lt_or_eq_of_le hl'.2 with hlt | rfl
    · have := hagr l (mem_irange.mpr ⟨hl'.1, by lia⟩)
      rwa [hgv, idx_gather _ _ _ _ hl'.1 (by lia)] at this
    · rw [← hnv]; exact hacc
  have hsym : ∀ a b, a < N → b < N → ent GL a b = ent GL b a := hgL.symm
  refine ⟨fun i hi l hl => ?_, ?_⟩
  · rcases le_total l i with h | h
    · exact lower i hi l (mem_irange.mpr ⟨(mem_irange.mp hl).1, h⟩)
    · rw [bil_symm _ _ _ _ hgM.transpose, lower l hl i (mem_irange.mpr ⟨(mem_irange.mp hi).1, h⟩)]
      obtain ⟨a, rfl, ha⟩ := nat_of_mem hi
      obtain ⟨c, rfl, hc⟩ := nat_of_mem hl
      exact hsym c a (by exact_mod_cast hc) (by exact_mod_cast ha)
  · rw [sq_iff_len]
    refine ⟨by have := length_gather vM π N (by lia); lia, fun v hv => ?_⟩
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hv
    have hr := hrow i hi
    have hmem := idx_mem (xs := vM) hr.1 hr.2.1
    exact_mod_cast ((hM.1 _).mp hmem).1

theorem fits_transport (vL vM GL GM U : List (List Int)) (gL gM : List (List Int)) (nL nM : List Int) (N : ℕ)
    (b : ℤ) (hL : SV GL N b vL) (hM : SV GM N b vM) (hT : specTransform U GM N = GL)
    (V : Matrix (Fin N) (Fin N) ℤ) (hUV : toM U N * V = 1) (hVU : V * toM U N = 1)
    (hgL : gL = vL.map fun v => timesG v GL N)
    (hnL : nL = (irange 1 (vL.length : ℤ)).map fun p => dotL gL⟦p⟧ vL⟦p⟧ N)
    (hgM : gM = vM.map fun v => timesG v GM N)
    (hnM : nM = (irange 1 (vM.length : ℤ)).map fun p => dotL gM⟦p⟧ vM⟦p⟧ N)
    (l : ℤ) (hl0 : 0 ≤ l) (hl : l ≤ N) (imgs : List (List Int)) (himg : ∀ s ∈ irange 1 l, imgs⟦s⟧ = U⟦s⟧) :
    FitsP gM nM imgs l GL ((irange 0 (N : ℤ)).map fun l => lcountL gL nL GL (unitsL N) l N) N := by
  intro j hj
  have hj' := mem_irange.mp hj
  rw [show l + 1 = l - 0 + 1 by ring, idx_irange_map _ hl0 hl]
  unfold lcountL
  rw [idx_map_irange _ (by lia) hj'.2, ite_eq_left (by lia)]
  subst hgL hnL hgM hnM
  rw [cntL_eq, cntL_eq]
  exact (count_transport vL vM GL GM U N b hL hM hT V hUV hVU imgs l hl himg _ _).symm

theorem complete (GL GM vL vM gL gM : List (List Int)) (nL nM : List Int) (N : ℕ) (b : ℤ) (hN : 1 ≤ N)
    (gLr : Gram GL N) (gMr : Gram GM N) (hL : SV GL N b vL) (hM : SV GM N b vM)
    (hgL : gL = vL.map fun v => timesG v GL N)
    (hnL : nL = (irange 1 (vL.length : ℤ)).map fun p => dotL gL⟦p⟧ vL⟦p⟧ N)
    (hgM : gM = vM.map fun v => timesG v GM N)
    (hnM : nM = (irange 1 (vM.length : ℤ)).map fun p => dotL gM⟦p⟧ vM⟦p⟧ N)
    (hb : ∀ j ∈ irange 1 (N : ℤ), GL⟦j⟧⟦j⟧ ≤ b) (hiso : specIsometric GL GM N) :
    FitsP gM nM [] 0 GL ((irange 0 (N : ℤ)).map fun l => lcountL gL nL GL (unitsL N) l N) N ∧
      ∃ π, GoodC vM gM nM GL ((irange 0 (N : ℤ)).map fun l => lcountL gL nL GL (unitsL N) l N) N π N := by
  obtain ⟨hdet, U, hU, hT⟩ := (isometric_iff GL GM N (by vjl_lia) gLr.sq gMr).mp hiso
  obtain ⟨V, hUV, hVU⟩ := isometry_invertible U GM GL N hT gMr.det_pos hdet
  have ftr := fits_transport vL vM GL GM U gL gM nL nM N b hL hM hT V hUV hVU hgL hnL hgM hnM
  refine ⟨ftr 0 le_rfl (by vjl_lia) [] (fun s hs => absurd (mem_irange.mp hs) (by vjl_lia)), ?_⟩
  have hshort : ∀ i ∈ irange 1 (N : ℤ), U⟦i⟧ ∈ vM := by
    intro i hi
    refine (hM.1 _).mpr ⟨?_, ?_, ?_⟩
    · obtain ⟨a, rfl, ha⟩ := nat_of_mem hi
      rw [hU.2 a (by exact_mod_cast ha)]
    · unfold formL; rw [rowval U GM GL N hT i i hi hi]
      obtain ⟨a, rfl, ha⟩ := nat_of_mem hi
      exact diag_pos gLr a (by exact_mod_cast ha)
    · unfold formL; rw [rowval U GM GL N hT i i hi hi]; exact hb i hi
  obtain ⟨hnl, -, hv⟩ := prog_vals hgM hnM
  let π : List Int := (irange 1 (N : ℤ)).map fun i => ((vM.idxOf U⟦i⟧ : ℕ) : ℤ) + 1
  have hπ : ∀ i ∈ irange 1 (N : ℤ), π⟦i⟧ = ((vM.idxOf U⟦i⟧ : ℕ) : ℤ) + 1 ∧
      ((vM.idxOf U⟦i⟧ : ℕ) : ℤ) + 1 ≤ vM.length ∧ vM⟦π⟦i⟧⟧ = U⟦i⟧ := by
    intro i hi
    have e : π⟦i⟧ = ((vM.idxOf U⟦i⟧ : ℕ) : ℤ) + 1 := idx_map_irange _ (mem_irange.mp hi).1 (mem_irange.mp hi).2
    have hlt := List.idxOf_lt_length_of_mem (hshort i hi)
    refine ⟨e, by vjl_lia, ?_⟩
    rw [e, idx_succ_getElem _ hlt, List.getElem_idxOf]
  have hgat : ∀ m : ℤ, 0 ≤ m → m ≤ N → ∀ s ∈ irange 1 m, (gatherL vM π m)⟦s⟧ = U⟦s⟧ := by
    intro m _ hm s hs
    have hs' := mem_irange.mp hs
    rw [idx_gather _ _ _ _ hs'.1 hs'.2, (hπ s (mem_irange.mpr ⟨hs'.1, by vjl_lia⟩)).2.2]
  refine ⟨π, fun i hi => ?_⟩
  have hi' := mem_irange.mp hi
  obtain ⟨e, hle, hvi⟩ := hπ i hi
  have hp : π⟦i⟧ ∈ irange 1 (vM.length : ℤ) := mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩
  obtain ⟨hgv, hnv⟩ := hv _ hp
  refine ⟨by vjl_lia, by vjl_lia, ?_, ?_, ?_⟩
  · rw [hnv, hvi]; exact rowval U GM GL N hT i i hi hi
  · intro t ht
    have ht' := mem_irange.mp ht
    rw [hgv, hvi, hgat (i - 1) (by vjl_lia) (by vjl_lia) t ht]
    exact rowval U GM GL N hT i t hi (mem_irange.mpr ⟨ht'.1, by vjl_lia⟩)
  · refine ftr i (by vjl_lia) hi'.2 _ fun s hs => ?_
    have hs' := mem_irange.mp hs
    have hlen := length_gather vM π (i - 1) (by vjl_lia)
    rcases lt_or_eq_of_le hs'.2 with h | rfl
    · rw [idx_append_left _ _ _ hs'.1 (by vjl_lia), hgat (i - 1) (by vjl_lia) (by vjl_lia) s
        (mem_irange.mpr ⟨hs'.1, by vjl_lia⟩)]
    · rw [idx_append_right _ _ _ (by vjl_lia), show s - ((gatherL vM π (s - 1)).length : ℤ) = 1 by vjl_lia, hvi]
      rfl

theorem rows_of_sq {G : List (List Int)} {N : ℕ} (h : Sq G N) : Rows G N N :=
  ⟨by rw [h.1], fun i hi => by
    obtain ⟨a, rfl, ha⟩ := nat_of_mem hi
    rw [h.2 a (by exact_mod_cast ha)]⟩

theorem sq_of_gramB {G : List (List Int)} {N : ℕ} {M : ℤ} (h : GramB G N M) : Sq G N := (gram_nat h).sq

theorem top_n_small {G : List (List Int)} {N : ℕ} {M : ℤ} (h : GramB G N M) :
    (N : ℤ) * N ≤ IntTy.i64.max / 2 := by
  have hs := small_nat h
  have hM : (1 : ℤ) ≤ M ^ (2 * N + 1) := one_le_pow₀ h.one
  have hF : (N : ℤ) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have : (N : ℤ) * N ≤ (N.factorial : ℤ) ^ 2 := by vjl_arith
  vjl_arith

theorem b_le {GL GM : List (List Int)} {M b i : ℤ} (hc : TopCtx GL GM M) (hi : i ≤ GL.length)
    (hb : b = 0 ∨ ∃ j ∈ irange 1 i, b = GL⟦j⟧⟦j⟧) : b ≤ M := by
  rcases hb with rfl | ⟨j, hj, rfl⟩
  · have := hc.gL.one; lia
  · have hj' := mem_irange.mp hj
    exact le_trans (le_abs_self _) (entG hc.gL j (mem_irange.mpr ⟨hj'.1, by lia⟩) j
      (mem_irange.mpr ⟨hj'.1, by lia⟩))

theorem vs_bnd {G : List (List Int)} {N : ℕ} {M b : ℤ} (hG : GramB G N M) (hN : 1 ≤ N) (hb0 : 0 ≤ b)
    (hbM : b ≤ M) {vs : List (List Int)} (hv : SV G N b vs) :
    ∀ p ∈ irange 1 (vs.length : ℤ), Bnd (Qb N M) vs⟦p⟧ N ∧ Bnd (N * (Qb N M * M)) (timesG vs⟦p⟧ G N) N := by
  intro p hp
  have h := short_bnd hG hN hb0 hbM ((hv.1 _).mp (Vjl.idx_mem (mem_irange.mp hp).1 (mem_irange.mp hp).2))
  exact ⟨h, bnd_timesG _ _ _ _ _ h (entG hG) (by lia)⟩

theorem vs_tg {G : List (List Int)} {N : ℕ} {M b : ℤ} (hG : GramB G N M) (hN : 1 ≤ N) (hb0 : 0 ≤ b)
    (hbM : b ≤ M) {vs : List (List Int)} (hv : SV G N b vs) : ∀ v ∈ vs, (N : ℤ) ≤ v.length ∧ TgOK v G N := by
  intro v hv'
  have hs := (hv.1 v).mp hv'
  exact ⟨by rw [hs.1], tgOK_of _ _ _ _ _ (short_bnd hG hN hb0 hbM hs) (entG hG) (budget hG hN).2.1⟩

theorem vs_dot {G : List (List Int)} {N : ℕ} {M b : ℤ} (hG : GramB G N M) (hN : 1 ≤ N) (hb0 : 0 ≤ b)
    (hbM : b ≤ M) {vs gs : List (List Int)} (hv : SV G N b vs) (hg : gs = vs.map fun v => timesG v G N) :
    ∀ p ∈ irange 1 (vs.length : ℤ), (N : ℤ) ≤ (gs⟦p⟧).length ∧ (N : ℤ) ≤ (vs⟦p⟧).length ∧ DotOK gs⟦p⟧ vs⟦p⟧ N := by
  intro p hp
  have hp' := mem_irange.mp hp
  obtain ⟨h1, h2⟩ := vs_bnd hG hN hb0 hbM hv p hp
  have hB := budget hG hN
  rw [hg, idx_map _ hp'.1 hp'.2]
  refine ⟨h2.1, h1.1, dotOK_of _ _ _ _ _ h2 h1 ?_⟩
  calc (N : ℤ) * (N * (Qb N M * M) * Qb N M) = N * (Qb N M * (N * (Qb N M * M))) := by ring
    _ ≤ _ := hB.2.2.1

theorem unit_bnd (N : ℕ) (t : ℤ) : Bnd 1 (unitL N t) N := by
  refine ⟨by unfold unitL; rw [length_map_irange _ (by lia)], fun j hj => ?_⟩
  unfold unitL; rw [idx_map_irange _ (mem_irange.mp hj).1 (mem_irange.mp hj).2]
  split_ifs <;> simp

theorem fp_shape (gL : List (List Int)) (nL : List Int) (GL : List (List Int)) (N : ℕ) :
    let fp := (irange 0 (N : ℤ)).map fun l => lcountL gL nL GL (unitsL N) l N
    (fp.length : ℤ) = N + 1 ∧ ∀ l ∈ irange 1 ((N : ℤ) + 1), ((fp⟦l⟧).length : ℤ) = N := by
  refine ⟨by simp [irange], fun l hl => ?_⟩
  have hl' := mem_irange.mp hl
  rw [show l = (l - 1) - 0 + 1 by ring, idx_irange_map _ (by lia) (by lia)]
  unfold lcountL; rw [length_map_irange _ (by lia)]

theorem lc_ok {GL : List (List Int)} {N : ℕ} {M b : ℤ} (hG : GramB GL N M) (hN : 1 ≤ N) (hb0 : 0 ≤ b)
    (hbM : b ≤ M) {vL gL : List (List Int)} {nL : List Int} (hv : SV GL N b vL)
    (hg : gL = vL.map fun v => timesG v GL N)
    (hn : nL = (irange 1 (vL.length : ℤ)).map fun p => dotL gL⟦p⟧ vL⟦p⟧ N) :
    ∀ l ∈ irange 0 (N : ℤ), LcOK gL nL GL (unitsL N) l N := by
  intro l hl
  have hl' := mem_irange.mp hl
  obtain ⟨hnl, hgl, hvals⟩ := prog_vals hg hn
  have sq := sq_of_gramB hG
  refine ⟨hl'.1, by lia, rows_of_sq sq, fun j hj => ⟨by lia, fun p hp => ?_⟩⟩
  have hj' := mem_irange.mp hj
  have hp' : p ∈ irange 1 (vL.length : ℤ) := by rw [mem_irange] at hp ⊢; lia
  obtain ⟨h1, h2⟩ := vs_bnd hG hN hb0 hbM hv p hp'
  rw [(hvals p hp').1]
  have hB := budget hG hN
  have hU : ((unitsL N).length : ℤ) = N := by unfold unitsL; rw [length_map_irange _ (by lia)]
  have hrow : ((GL⟦j⟧).length : ℤ) = N := by
    obtain ⟨a, rfl, ha⟩ := nat_of_mem (mem_irange.mpr ⟨by lia, hj'.2⟩ : j ∈ irange 1 (N : ℤ))
    rw [sq.2 a (by exact_mod_cast ha)]
  refine ⟨hl'.1, by lia, by lia, by lia, h2.1, fun t ht => ?_⟩
  have ht' := mem_irange.mp ht
  rw [show (unitsL N)⟦t⟧ = unitL N t from idx_map_irange _ ht'.1 (by lia)]
  exact ⟨(unit_bnd N t).1, dotOK_of _ _ _ _ _ h2 (unit_bnd N t) hB.2.2.2⟩

theorem fits_ok {GL GM : List (List Int)} {N : ℕ} {M b : ℤ} (hG : GramB GL N M) (hGM : GramB GM N M)
    (hN : 1 ≤ N) (hb0 : 0 ≤ b) (hbM : b ≤ M) {vM gM : List (List Int)} {nM : List Int} (hv : SV GM N b vM)
    (hg : gM = vM.map fun v => timesG v GM N)
    (hn : nM = (irange 1 (vM.length : ℤ)).map fun p => dotL gM⟦p⟧ vM⟦p⟧ N)
    (gL : List (List Int)) (nL : List Int) :
    FitsOK gM nM [] 0 GL ((irange 0 (N : ℤ)).map fun l => lcountL gL nL GL (unitsL N) l N) N := by
  obtain ⟨hnl, hgl, hvals⟩ := prog_vals hg hn
  have sq := sq_of_gramB hG
  obtain ⟨hf1, hf2⟩ := fp_shape gL nL GL N
  refine ⟨le_rfl, fun j hj => ?_⟩
  have hj' := mem_irange.mp hj
  obtain ⟨a, rfl, ha⟩ := nat_of_mem hj
  have hrow := sq.2 a (by exact_mod_cast ha)
  have h1 := hf2 1 (mem_irange.mpr ⟨le_rfl, by lia⟩)
  refine ⟨by rw [sq.1]; lia, by rw [hrow]; lia, by simp only [Int.zero_add]; lia,
    by simp only [Int.zero_add]; lia, by lia, fun p hp => ?_⟩
  have hp' : p ∈ irange 1 (vM.length : ℤ) := by rw [mem_irange] at hp ⊢; lia
  obtain ⟨h1', -⟩ := vs_bnd hGM hN hb0 hbM hv p hp'
  rw [(hvals p hp').1]
  exact ⟨le_rfl, by simp, by lia, by lia, (bnd_timesG _ _ _ _ _ h1' (entG hGM) (by lia)).1,
    fun t ht => absurd (mem_irange.mp ht) (by lia)⟩

theorem sctx_ok {GL GM : List (List Int)} {N : ℕ} {M b : ℤ} (hG : GramB GL N M) (hGM : GramB GM N M)
    (hN : 1 ≤ N) (hb0 : 0 ≤ b) (hbM : b ≤ M) {vM gM : List (List Int)} {nM : List Int} (hv : SV GM N b vM)
    (hg : gM = vM.map fun v => timesG v GM N)
    (hn : nM = (irange 1 (vM.length : ℤ)).map fun p => dotL gM⟦p⟧ vM⟦p⟧ N)
    (gL : List (List Int)) (nL : List Int) :
    SCtx vM gM nM GL ((irange 0 (N : ℤ)).map fun l => lcountL gL nL GL (unitsL N) l N) N := by
  obtain ⟨hnl, hgl, hvals⟩ := prog_vals hg hn
  obtain ⟨hf1, hf2⟩ := fp_shape gL nL GL N
  have hB := budget hGM hN
  refine ⟨by lia, by lia, by lia, rows_of_sq (sq_of_gramB hG), by lia, fun l hl => by rw [hf2 l hl],
    Qb N M, N * (Qb N M * M), hB.1, mul_nonneg (by lia) (mul_nonneg hB.1 (by vjl_arith [hGM.one])), hB.2.2.1, fun p hp => ?_, fun p hp => ?_⟩
  · exact (vs_bnd hGM hN hb0 hbM hv p hp).1
  · have hp' : p ∈ irange 1 (vM.length : ℤ) := by rw [mem_irange] at hp ⊢; lia
    rw [(hvals p hp').1]; exact (vs_bnd hGM hN hb0 hbM hv p hp').2

theorem gather_rows {vM : List (List Int)} {π : List Int} {N : ℕ} {nM : List Int}
    (hnl : (nM.length : ℤ) = vM.length) {gM GL fp : List (List Int)} (hπ : GoodC vM gM nM GL fp N π N) :
    ∀ i ∈ irange 1 (N : ℤ), (gatherL vM π N)⟦i⟧ ∈ vM := by
  intro i hi
  have h := hπ i hi
  rw [idx_gather _ _ _ _ (mem_irange.mp hi).1 (mem_irange.mp hi).2]
  exact Vjl.idx_mem h.1 (by lia)

theorem verify_ok {GL GM : List (List Int)} {N : ℕ} {M b : ℤ} (hG : GramB GL N M) (hGM : GramB GM N M)
    (hN : 1 ≤ N) (hb0 : 0 ≤ b) (hbM : b ≤ M) {vM U : List (List Int)} (hv : SV GM N b vM)
    (hrows : ∀ i ∈ irange 1 (N : ℤ), U⟦i⟧ ∈ vM) (hlen : (U.length : ℤ) = N) :
    Rows U N N ∧ Rows GM N N ∧ Rows GL N N ∧ ∀ i ∈ irange 1 (N : ℤ), TgOK U⟦i⟧ GM N ∧
      ∀ l ∈ irange 1 (N : ℤ), DotOK (timesG U⟦i⟧ GM N) U⟦l⟧ N := by
  have hB := budget hGM hN
  have bnd : ∀ i ∈ irange 1 (N : ℤ), Bnd (Qb N M) U⟦i⟧ N := fun i hi =>
    short_bnd hGM hN hb0 hbM ((hv.1 _).mp (hrows i hi))
  refine ⟨⟨by lia, fun i hi => (bnd i hi).1⟩, rows_of_sq (sq_of_gramB hGM), rows_of_sq (sq_of_gramB hG),
    fun i hi => ⟨tgOK_of _ _ _ _ _ (bnd i hi) (entG hGM) hB.2.1, fun l hl => ?_⟩⟩
  refine dotOK_of _ _ _ _ _ (bnd_timesG _ _ _ _ _ (bnd i hi) (entG hGM) (by lia)) (bnd l hl) ?_
  calc (N : ℤ) * (N * (Qb N M * M) * Qb N M) = N * (Qb N M * (N * (Qb N M * M))) := by ring
    _ ≤ _ := hB.2.2.1

theorem det_of_bar {G : List (List Int)} {N : ℕ} {A : List Int} (hN : 1 ≤ N) (h : BarOK G N A) :
    A⟦(N : ℤ) * N⟧ = specDet G N := by
  have hN' : (N : ℤ) ∈ irange 1 (N : ℤ) := mem_irange.mpr ⟨by lia, le_rfl⟩
  have := h.2 N hN' N (mem_irange.mpr ⟨le_rfl, le_rfl⟩)
  rw [show ((N : ℤ) - 1) * N + N = N * N by ring] at this
  rw [this, det_eq_lead]
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 1 := ⟨N - 1, by lia⟩
  rw [lead_succ]; congr 1 <;> lia

theorem ens_none (GL GM : List (List Int)) (sq : Sq GL GL.length)
    (g : Gram GM GL.length) (h : ¬ specIsometric GL GM GL.length) : isometry_backtrack.ensures GL GM [] :=
  Or.inr ⟨(isometric_f_iff GL GM _ sq g).mpr h, rfl⟩

theorem ens_iso (GL GM U : List (List Int)) (hN : 1 ≤ GL.length) (gL : Gram GL GL.length)
    (gM : Gram GM GL.length) (hdet : specDet GL GL.length = specDet GM GL.length) (hU : Sq U GL.length)
    (hT : specTransform U GM GL.length = GL) : isometry_backtrack.ensures GL GM U :=
  Or.inl ⟨(isometric_iff GL GM _ (by lia) gL.sq gM).mpr ⟨hdet, U, hU, hT⟩, (square_iff U _).mpr hU,
    transform_ok U GM _ hU gM.sq, hT⟩

theorem ens_zero (GL GM : List (List Int)) (h : (GL.length : ℤ) = 0) : isometry_backtrack.ensures GL GM [] := by
  have h0 : GL = [] := List.length_eq_zero_iff.mp (by exact_mod_cast h)
  subst h0
  refine Or.inl ⟨Or.inl (by simp), ⟨by simp, fun i hi => absurd (mem_irange.mp hi) (by simp; lia)⟩,
    fun i hi => absurd (mem_irange.mp hi) (by simp; lia), by simp [specTransform, irange]⟩

theorem top_ctx (GL GM : List (List Int)) (h : isometry_backtrack.requires GL GM) (hN : (GL.length : ℤ) ≠ 0)
    {A B : List Int} (hA : BarOK GL GL.length A) (hB : BarOK GM GL.length B)
    (he : ¬ A⟦(GL.length : ℤ) * GL.length⟧ ≠ B⟦(GL.length : ℤ) * GL.length⟧) : ∃ M, TopCtx GL GM M := by
  have hN' : 1 ≤ GL.length := by lia
  obtain ⟨M, h1, h2, h3⟩ := gram_both GL GM h hN'
  refine ⟨M, hN', h3, h1, h2, ?_⟩
  rw [← det_of_bar hN' hA, ← det_of_bar hN' hB]; exact not_not.mp he

theorem det_ne (GL GM : List (List Int)) (h : isometry_backtrack.requires GL GM) (hN : (GL.length : ℤ) ≠ 0)
    {A B : List Int} (hA : BarOK GL GL.length A) (hB : BarOK GM GL.length B)
    (he : A⟦(GL.length : ℤ) * GL.length⟧ ≠ B⟦(GL.length : ℤ) * GL.length⟧) :
    isometry_backtrack.ensures GL GM [] := by
  have hN' : 1 ≤ GL.length := by lia
  obtain ⟨M, h1, h2, -⟩ := gram_both GL GM h hN'
  refine ens_none GL GM (gram_nat h1).sq (gram_nat h2) fun hiso => he ?_
  rw [det_of_bar hN' hA, det_of_bar hN' hB]
  exact ((isometric_iff GL GM _ (by lia) (gram_nat h1).sq (gram_nat h2)).mp hiso).1


theorem _root_.IsometryBacktrack.isometry_backtrack.proof : IsometryBacktrack.isometry_backtrack.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  case «isometry_backtrack.entry.post()» => exact ens_zero GL GM ‹_›
  case «isometry_backtrack.entry.pre.bareiss» =>
    obtain ⟨M, h1, -, -⟩ := gram_both GL GM (by req) (by vjl_lia); exact ⟨M, h1⟩
  case «isometry_backtrack.entry.pre.bareiss.2» =>
    obtain ⟨M, -, h2, -⟩ := gram_both GL GM (by req) (by vjl_lia); exact ⟨M, h2⟩
  case «isometry_backtrack.entry.overflow.mul(GL)» | «isometry_backtrack.entry.overflow.mul(GL).2» =>
    obtain ⟨M, h1, -, -⟩ := gram_both GL GM (by req) (by vjl_lia)
    apply i64_of_abs
    rw [abs_of_nonneg (by positivity)]
    exact (top_n_small h1).trans (by decide)
  case «isometry_backtrack.entry.bounds.GL[GL]» =>
    have : (1 : ℤ) ≤ GL.length := by vjl_lia
    exact ⟨by vjl_arith, by rw [bareiss_post.1]⟩
  case «isometry_backtrack.entry.bounds.GL[GL].2» =>
    have : (1 : ℤ) ≤ GL.length := by vjl_lia
    exact ⟨by vjl_arith, by rw [bareiss_post.1]⟩
  case «isometry_backtrack.entry.post().2» => exact det_ne GL GM (by req) ‹_› bareiss_post_1 bareiss_post ‹_›
  case «isometry_backtrack.entry.inv.loop1.ctx» => exact top_ctx GL GM (by req) ‹_› bareiss_post_1 bareiss_post ‹_›
  case «isometry_backtrack.loop1.bounds.GL[i].2» =>
    obtain ⟨M, hc⟩ := ctx
    subst nlen
    obtain ⟨a, ha, hlen⟩ : ∃ a : ℕ, i = a ∧ ((GL⟦(a : ℤ) + 1⟧).length : ℤ) = GL.length :=
      ⟨i.toNat, by vjl_lia, by rw [(sq_of_gramB hc.gL).2 i.toNat (by vjl_lia)]⟩
    subst ha; vjl_lia
  case «isometry_backtrack.loop1.inv.loop1.bge» =>
    intro j hj
    rw [mem_irange] at hj
    rcases lt_or_eq_of_le hj.2 with h | rfl
    · exact le_trans (bge j (mem_irange.mpr ⟨hj.1, by vjl_lia⟩)) (le_max_left _ _)
    · exact le_max_right _ _
  case «isometry_backtrack.loop1.inv.loop1.bin» =>
    rcases le_total b GL⟦i + 1⟧⟦i + 1⟧ with h | h
    · exact Or.inr ⟨i + 1, mem_irange.mpr ⟨by vjl_lia, le_rfl⟩, max_eq_right h⟩
    · rw [max_eq_left h]
      rcases bin with h0 | ⟨j, hj, e⟩
      · exact Or.inl h0
      · exact Or.inr ⟨j, mem_irange.mpr ⟨(mem_irange.mp hj).1, by have := (mem_irange.mp hj).2; vjl_lia⟩, e⟩
  case «isometry_backtrack.loop1.pre.short_vectors.1» => top_post; exact ⟨M, hc.gL, bnn, hbM⟩
  case «isometry_backtrack.loop1.pre.short_vectors.2.1» => top_post; exact ⟨M, hc.gM, bnn, hbM⟩
  case «isometry_backtrack.loop1.pre.short_vectors.2» | «isometry_backtrack.loop1.pre.short_vectors.2.2» => top_post; exact_mod_cast hN
  case «isometry_backtrack.loop1.pre.gram_images.2» => top_post; exact rows_of_sq gLr.sq
  case «isometry_backtrack.loop1.pre.gram_images.2.2» => top_post; exact rows_of_sq gMr.sq
  case «isometry_backtrack.loop1.pre.gram_images.3» => top_post; exact vs_tg hc.gL hN bnn hbM short_vectors_post₁
  case «isometry_backtrack.loop1.pre.gram_images.2.3» => top_post; exact vs_tg hc.gM hN bnn hbM short_vectors_post₁
  case «isometry_backtrack.loop1.pre.norms_of.2» | «isometry_backtrack.loop1.pre.norms_of.2.2» => top_post; exact le_of_eq (by simp)
  case «isometry_backtrack.loop1.pre.norms_of.3» => top_post; exact vs_dot hc.gL hN bnn hbM short_vectors_post₁ rfl
  case «isometry_backtrack.loop1.pre.norms_of.2.3» => top_post; exact vs_dot hc.gM hN bnn hbM short_vectors_post₁ rfl
  case «isometry_backtrack.loop1.pre.gram_images.4» | «isometry_backtrack.loop1.pre.gram_images.2.4» |
      «isometry_backtrack.loop1.pre.unit_vectors.2» | «isometry_backtrack.loop1.pre.fingerprint.2» |
      «isometry_backtrack.loop1.pre.search.3» | «isometry_backtrack.loop1.pre.verify.6» =>
    obtain ⟨M, h⟩ := ctx
    rw [nlen]
    exact h.gL.dimension_le
  case «isometry_backtrack.loop1.pre.fingerprint.3» => top_post; exact lc_ok hc.gL hN bnn hbM short_vectors_post₁_1 rfl rfl
  case «isometry_backtrack.loop1.pre.fits» => top_post; exact fits_ok hc.gL hc.gM hN bnn hbM short_vectors_post₁ rfl rfl _ _
  case «isometry_backtrack.loop1.pre.search.1» => top_post; exact sctx_ok hc.gL hc.gM hN bnn hbM short_vectors_post₁ rfl rfl _ _
  case «isometry_backtrack.loop1.pre.search.2» =>
    top_post
    have native : shortVectorLimit < IntTy.i64.max := by decide
    simp only [List.length_map, length_irange]
    vjl_lia
  case «isometry_backtrack.loop1.post(none)» =>
    top_post
    refine ens_none GL GM gLr.sq gMr fun hiso => ‹¬_ = true› (fits_post.mpr ?_)
    exact (complete GL GM _ _ _ _ _ _ _ b hN gLr gMr short_vectors_post₁_1 short_vectors_post₁ rfl rfl rfl rfl bge hiso).1
  case «isometry_backtrack.loop1.pre.verify.2» | «isometry_backtrack.loop1.pre.verify.3» | «isometry_backtrack.loop1.pre.verify.4» |
      «isometry_backtrack.loop1.pre.verify.5» =>
    top_post
    obtain ⟨π, hπ, rfl⟩ := search_post₂ fun e => by
      have := ‹((_ : List (List Int)).length : ℤ) = _›
      rw [e, List.length_nil, Nat.cast_zero] at this; exact absurd this (by vjl_lia)
    have hv := verify_ok hc.gL hc.gM hN bnn hbM short_vectors_post₁
      (gather_rows (prog_vals rfl rfl).1 hπ) ‹_›
    first | exact hv.1 | exact hv.2.1 | exact hv.2.2.1 | exact hv.2.2.2
  case «isometry_backtrack.loop1.post(res)» =>
    top_post
    obtain ⟨π, hπ, rfl⟩ := search_post₂ fun e => by
      have := ‹((_ : List (List Int)).length : ℤ) = _›
      rw [e, List.length_nil, Nat.cast_zero] at this; exact absurd this (by vjl_lia)
    obtain ⟨-, hsq⟩ := good_ver _ _ _ _ _ _ _ b gMr gLr short_vectors_post₁ rfl rfl π hπ
    exact ens_iso GL GM _ hN gLr gMr hc.det hsq
      (transform_of_ver _ GM GL _ gLr.sq (verify_post.mp rfl))
  case «isometry_backtrack.loop1.post(none).2» =>
    top_post
    obtain ⟨π, hπ, rfl⟩ := search_post₂ fun e => by
      have := ‹((_ : List (List Int)).length : ℤ) = _›
      rw [e, List.length_nil, Nat.cast_zero] at this; exact absurd this (by vjl_lia)
    obtain ⟨hver, -⟩ := good_ver _ _ _ _ _ _ _ b gMr gLr short_vectors_post₁ rfl rfl π hπ
    exact absurd (verify_post.mpr hver) ‹_›
  case «isometry_backtrack.loop1.post(none).3» =>
    top_post
    have hnil : res = [] := by
      by_contra hne
      obtain ⟨π, -, e⟩ := search_post₂ hne
      apply ‹¬(res.length : ℤ) = _›
      rw [e, length_gather _ _ _ (by vjl_lia)]
    refine ens_none GL GM gLr.sq gMr fun hiso => ?_
    obtain ⟨π, hπ⟩ := (complete GL GM _ _ _ _ _ _ _ b hN gLr gMr short_vectors_post₁_1 short_vectors_post₁ rfl rfl rfl rfl
      bge hiso).2
    exact search_post₁ hnil π hπ
  all_goals vjl_close2

theorem _root_.IsometryBacktrack.is_isometric_backtrack.proof : IsometryBacktrack.is_isometric_backtrack.Obligations := by
  vjl_auto2
  case «is_isometric_backtrack.entry.post(GL).2» => intro h; simp_all
  case «is_isometric_backtrack.entry.post(res).1» =>
    intro h
    rcases isometry_backtrack_post with ⟨hiso, -⟩ | ⟨-, hl⟩
    · exact hiso
    · simp [hl] at h
  case «is_isometric_backtrack.entry.post(res).2» =>
    intro h
    rcases isometry_backtrack_post with ⟨-, hsq, -⟩ | ⟨hf, -⟩
    · have := hsq.1; simp only [decide_eq_true_eq] at h; vjl_lia
    · exact hf

theorem sq_leading (A : List (List Int)) (n : ℕ) (h : Sq A n) (k : ℕ) (hk : k ≤ n) : Sq (specLeading A k) k := by
  refine ⟨length_map_irange_nat _ _, fun a ha => ?_⟩
  unfold specLeading
  rw [idx_map_irange_nat _ _ _ ha, length_slice, h.2 a (by lia)]
  lia

theorem gram_d (A : List (List Int)) (n : ℕ) : specGramOkDefined A n := by
  intro hsq
  have sq := (square_iff A n).mp hsq
  have len := sq.1
  have bnd : ∀ i ∈ irange 1 (n : ℤ), 1 ≤ i ∧ i ≤ A.length ∧ ((A⟦i⟧).length : ℤ) = n := fun i hi => by
    obtain ⟨a, rfl, ha⟩ := nat_of_mem hi
    exact ⟨by vjl_lia, by rw [sq.1]; vjl_lia, by rw [sq.2 a (by exact_mod_cast ha)]⟩
  refine ⟨fun i hi _ j hj _ => ?_, fun _ => ⟨fun k hk _ => ?_, fun _ => fun i hi _ j hj _ => ?_⟩⟩
  · have := bnd i hi; have := bnd j hj
    exact ⟨⟨by vjl_lia, by vjl_lia⟩, ⟨by vjl_lia, by vjl_lia⟩, ⟨by vjl_lia, by vjl_lia⟩, ⟨by vjl_lia, by vjl_lia⟩⟩
  · obtain ⟨c, rfl, hc⟩ := nat_of_mem hk
    refine ⟨fun p hp => ?_, ?_⟩
    · have hp' := mem_irange.mp hp
      have := bnd p (mem_irange.mpr ⟨hp'.1, by vjl_lia⟩)
      exact ⟨⟨by vjl_lia, by vjl_lia⟩, Or.inr ⟨le_rfl, by vjl_lia⟩⟩
    · have := det_ok (c + 1) (specLeading A ((c + 1 : ℕ) : ℤ)) (sq_leading A n sq (c + 1) (by vjl_lia))
      rwa [show ((c + 1 : ℕ) : ℤ) = (c : ℤ) + 1 by push_cast; ring] at this
  · have := bnd i hi; have := bnd j hj
    exact ⟨⟨by vjl_lia, by vjl_lia⟩, by vjl_lia, by vjl_lia⟩


end IsometryBacktrack
