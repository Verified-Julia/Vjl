/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import IsometryBacktrack.Bareiss
import IsometryBacktrack.VectorOperations
import Mathlib.Algebra.Order.BigOperators.Ring.Finset

open Vjl Vjl.Logic
set_option autoImplicit false

namespace IsometryBacktrack

open IsoMath


theorem bar_ent {G : List (List Int)} {n : Int} {A : List Int} (hA : BarOK G n A) (i j : Int)
    (h1 : 1 ≤ i) (h2 : i ≤ j) (h3 : j ≤ n) :
    A⟦(i - 1) * n + j⟧ = bord (ent G) (i - 1).toNat (i - 1).toNat (j - 1).toNat :=
  hA.2 i (mem_irange.mpr ⟨h1, by lia⟩) j (mem_irange.mpr ⟨h2, h3⟩)

theorem piv_eq {G : List (List Int)} {n : Int} {A : List Int} (hA : BarOK G n A) (k : Int)
    (h0 : 0 ≤ k) (h1 : k ≤ n) : piv A n k = lead (ent G) k.toNat := by
  unfold piv
  split_ifs with hk
  · subst hk; simp [lead_zero]
  · rw [bar_ent hA k k (by lia) le_rfl h1, show k.toNat = (k - 1).toNat + 1 by lia, lead_succ]

theorem lsumP_eq {G : List (List Int)} {n : Int} {A : List Int} (hA : BarOK G n A) (x : List Int)
    (k : Int) (hk : 1 ≤ k) : ∀ d : ℕ, k + d ≤ n →
    lsumP A n x k (k + d) = ∑ j ∈ Finset.Ico k.toNat (k.toNat + d),
      bord (ent G) (k - 1).toNat (k - 1).toNat j * xf x j := by
  intro d
  induction d with
  | zero => intro _; simp [lsumP, Vjl.irange_empty (a := k + 1) (b := k) (by lia)]
  | succ d ih =>
    intro hd
    unfold lsumP at ih ⊢
    rw [show k + ((d + 1 : ℕ) : Int) = k + d + 1 by push_cast; ring, sum_irange_snoc _ (by lia),
      ih (by lia), ← Nat.add_assoc, Finset.sum_Ico_succ_top (by lia),
      bar_ent hA k (k + d + 1) hk (by lia) (by lia)]
    congr 2
    · congr 1; lia
    · simp only [xf]; congr 1; lia

theorem lsum_eq {G : List (List Int)} {n : Int} {A : List Int} (hA : BarOK G n A) (x : List Int)
    (k : Int) (hk : 1 ≤ k) (hkn : k ≤ n) :
    lsum A n x k = ∑ j ∈ Finset.Ico k.toNat n.toNat, bord (ent G) (k - 1).toNat (k - 1).toNat j * xf x j := by
  have := lsumP_eq hA x k hk (n - k).toNat (by lia)
  rw [show k + ((n - k).toNat : Int) = n by lia, show k.toNat + (n - k).toNat = n.toNat by lia] at this
  exact this

theorem wv_eq {G : List (List Int)} {n : Int} {A : List Int} (hA : BarOK G n A) (x : List Int)
    (j : Int) (h1 : 1 ≤ j) (h2 : j ≤ n) :
    wv A n x j = W (ent G) n.toNat (xf x) (j - 1).toNat := by
  rw [W_split _ _ _ _ (by lia), wv, piv_eq hA j (by lia) h2, lsum_eq hA x j h1 h2,
    show (j - 1).toNat + 1 = j.toNat by lia]
  simp only [xf]
  rw [show ((j - 1).toNat : Int) + 1 = j by lia]

theorem pnormAux_eq {G : List (List Int)} {n M : Int} {A : List Int} (hG : GramB G n M) (hA : BarOK G n A)
    (x : List Int) : ∀ d : ℕ, (d : Int) ≤ n →
    pnormAux A n x d = T (ent G) n.toNat (xf x) (n - d).toNat := by
  intro d
  induction d with
  | zero => intro _; simp [pnormAux, T_top]
  | succ d ih =>
    intro hd
    have hpos := hG.gram.lead_pos
    unfold pnormAux
    rw [ih (by lia), piv_eq hA _ (by lia) (by lia), piv_eq hA _ (by lia) (by lia),
      wv_eq hA x _ (by lia) (by lia)]
    have e1 : (n - ((d + 1 : ℕ) : Int)).toNat + 1 = (n - d).toNat := by lia
    have e2 : (n - d - 1).toNat = (n - ((d + 1 : ℕ) : Int)).toNat := by lia
    rw [e2, ← e1]
    exact T_exact _ _ _ hG.gram.symm _ (by lia) (hpos _ (by lia)).ne' (hpos _ (by lia)).ne'

theorem pnorm_eq {G : List (List Int)} {n M : Int} {A : List Int} (hG : GramB G n M) (hA : BarOK G n A)
    (x : List Int) (k : Int) (h0 : 0 ≤ k) (h1 : k ≤ n) :
    pnorm A n x k = T (ent G) n.toNat (xf x) k.toNat := by
  unfold pnorm
  rw [pnormAux_eq hG hA x _ (by lia)]
  congr 1; lia

theorem formL_eq (G : List (List Int)) (v : List Int) (N : ℕ) :
    formL G v N = T (ent G) N (xf v) 0 := by
  have h1 : ∀ c : Fin N, tg v G N ((c : ℤ) + 1) =
      ∑ a : Fin N, v⟦(a : ℤ) + 1⟧ * G⟦(a : ℤ) + 1⟧⟦(c : ℤ) + 1⟧ := fun c => by
    unfold tg; rw [sum_irange]
  have h2 : formL G v N = ∑ c : Fin N, tg v G N ((c : ℤ) + 1) * v⟦(c : ℤ) + 1⟧ := by
    unfold formL dotL
    rw [List.map_congr_left (g := fun j => tg v G N j * v⟦j⟧) fun j hj => by
      rw [mem_irange] at hj; rw [timesG, idx_map_irange _ hj.1 hj.2], sum_irange]
  rw [h2, T_zero, ← Fin.sum_univ_eq_sum_range]
  simp_rw [h1, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => ent G a j * xf v a * xf v j)]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [ent, xf]; ring

theorem sqrt_facts (Q : ℤ) (h : 0 ≤ Q) :
    0 ≤ Int.sqrt Q ∧ Int.sqrt Q * Int.sqrt Q ≤ Q ∧ Q < (Int.sqrt Q + 1) * (Int.sqrt Q + 1) := by
  obtain ⟨q, rfl⟩ : ∃ q : ℕ, Q = q := ⟨Q.toNat, by lia⟩
  unfold Int.sqrt
  simp only [Int.toNat_natCast]
  refine ⟨by vjl_arith, by exact_mod_cast Nat.sqrt_le q, by exact_mod_cast Nat.lt_succ_sqrt q⟩

theorem abs_le_sqrt (x Q : ℤ) (h : x ^ 2 ≤ Q) : |x| ≤ Int.sqrt Q := by
  have hQ : 0 ≤ Q := le_trans (sq_nonneg x) h
  obtain ⟨h0, -, h2⟩ := sqrt_facts Q hQ
  by_contra hc
  push Not at hc
  have : (Int.sqrt Q + 1) * (Int.sqrt Q + 1) ≤ |x| * |x| := by vjl_arith
  rw [abs_mul_abs_self] at this
  vjl_arith

theorem le_of_sq_le {a c : ℤ} (ha : 0 ≤ a) (hc : 0 ≤ c) (h : a * a ≤ c * c) : a ≤ c := by
  by_contra h'; push Not at h'; vjl_arith


theorem eb_arith (N F F' M b P P1 X : ℤ) (hN : 1 ≤ N) (M1 : 1 ≤ M) (bM : b ≤ M)
    (hF : F = N * F') (hNF : N ≤ F) (hF' : 1 ≤ F') (hP : P = P1 * M) (hP1 : 1 ≤ P1) (X0 : 0 ≤ X)
    (XX : X * X ≤ b * (F' * P1)) :
    1 ≤ F * P ∧ M ≤ F * P ∧ N * X ≤ F * P * M ∧ N * N * M * (X * X) ≤ F * P * (F * P) * M := by
  have hP1M : 1 ≤ P := by rw [hP]; exact one_le_mul_of_one_le_of_one_le hP1 M1
  have hF1 : 1 ≤ F := le_trans hN hNF
  have e1 : N * N * (X * X) ≤ N * N * (b * (F' * P1)) := mul_le_mul_of_nonneg_left XX (by vjl_arith)
  have e2 : N * N * (b * (F' * P1)) ≤ N * N * (M * (F' * P1)) :=
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right bM (by vjl_arith)) (by vjl_arith)
  have e3 : N * N * (M * (F' * P1)) = N * F * P := by rw [hF, hP]; ring
  have e4 : N * F * P ≤ F * F * P := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hNF (by vjl_arith)) (by vjl_arith)
  have e5 : F * F * P ≤ F * P * (F * P) := by
    vjl_arith [mul_le_mul_of_nonneg_left hP1M (show 0 ≤ F * F * P by vjl_arith)]
  have hsq : N * N * (X * X) ≤ F * P * (F * P) := by vjl_arith
  refine ⟨one_le_mul_of_one_le_of_one_le hF1 hP1M, ?_, ?_, ?_⟩
  · rw [hP]
    vjl_arith [mul_le_mul_of_nonneg_right (one_le_mul_of_one_le_of_one_le hF1 hP1) (show 0 ≤ M by lia)]
  · apply le_of_sq_le (by vjl_arith) (by vjl_arith)
    have : F * P * (F * P) ≤ F * P * M * (F * P * M) := by
      have h0 : 0 ≤ F * P * (F * P) := by vjl_arith
      have hM2 : 1 ≤ M * M := one_le_mul_of_one_le_of_one_le M1 M1
      have := mul_le_mul_of_nonneg_left hM2 h0
      vjl_arith [show F * P * M * (F * P * M) = F * P * (F * P) * (M * M) by ring]
    grind
  · have := mul_le_mul_of_nonneg_right hsq (show 0 ≤ M by lia)
    vjl_arith

theorem eb_of {G : List (List Int)} {A : List Int} {n b M : Int} {x : List Int} {k : Int}
    (hG : GramB G n M) (hA : BarOK G n A) (b0 : 0 ≤ b) (bM : b ≤ M) (n1 : 1 ≤ n) (k0 : 0 ≤ k) (kn : k ≤ n)
    (len : n ≤ x.length) (hpn : pnorm A n x k ≤ piv A n k * b) :
    EB G A n b x k ((n.toNat.factorial : ℤ) * M ^ n.toNat) M
      (Int.sqrt (b * (((n.toNat - 1).factorial : ℤ) * M ^ (n.toNat - 1)))) := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by vjl_lia⟩
  simp only [Int.toNat_natCast]
  have hN : 1 ≤ N := by exact_mod_cast n1
  have M1 := hG.one
  have hsym : ∀ a c, a < N → c < N → ent G a c = ent G c a := by simpa using hG.gram.symm
  have hpos : ∀ m ≤ N, 0 < lead (ent G) m := by simpa using hG.gram.lead_pos
  have hb : ∀ a c, a < N → c < N → |ent G a c| ≤ M := by simpa using hG.ent_le
  have hsmall := hG.small
  simp only [Int.toNat_natCast] at hsmall
  have hQ0 : 0 ≤ b * (((N - 1).factorial : ℤ) * M ^ (N - 1)) := by
    have := one_le_pow₀ (n := N - 1) M1; vjl_arith
  obtain ⟨X0, XX, -⟩ := sqrt_facts _ hQ0
  obtain ⟨D1, MD, nX, nnX⟩ := eb_arith N N.factorial (N - 1).factorial M b (M ^ N) (M ^ (N - 1)) _
    (by exact_mod_cast hN) M1 bM
    (by obtain ⟨m, rfl⟩ : ∃ m, N = m + 1 := ⟨N - 1, by vjl_lia⟩; simp [Nat.factorial_succ])
    (by exact_mod_cast Nat.self_le_factorial N)
    (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _))
    (by rw [← pow_succ]; congr 1; vjl_lia) (one_le_pow₀ M1) X0 XX
  refine ⟨hG, hA, b0, bM, n1, k0, kn, len, M1, X0, MD, nX, nnX, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have : (N.factorial : ℤ) * M ^ N * ((N.factorial : ℤ) * M ^ N) * M =
        (N.factorial : ℤ) ^ 2 * M ^ (2 * N + 1) := by ring
    rw [this]; vjl_arith
  · intro i hi j hj
    rw [mem_irange] at hi hj
    rw [bar_ent hA i j hi.1 hj.1 hj.2]
    refine le_trans (bord_abs_le _ N M hb _ _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia)) ?_
    exact fact_mono M M1 _ _ (by vjl_lia)
  · intro i hi
    rw [mem_irange] at hi
    rw [piv_eq hA i hi.1 hi.2]
    refine ⟨by have := hpos i.toNat (by vjl_lia); vjl_lia, ?_⟩
    exact le_trans (le_abs_self _) (le_trans (lead_abs_le _ N M hb _ (by vjl_lia)) (fact_mono M M1 _ _ (by vjl_lia)))
  · intro j hj
    rw [mem_irange] at hj
    rw [pnorm_eq hG hA x k k0 kn, piv_eq hA k k0 kn] at hpn
    have := coord_sq_le (ent G) N hsym hpos M hb (xf x) b b0 k.toNat (j - 1).toNat (by vjl_lia) (by vjl_lia)
      (by simpa using hpn)
    simp only [xf, show ((j - 1).toNat : ℤ) + 1 = j by vjl_lia] at this
    exact abs_le_sqrt _ _ this
  · intro j hj
    rw [mem_irange] at hj
    rw [pnorm_eq hG hA x k k0 kn, piv_eq hA k k0 kn] at hpn
    rw [pnorm_eq hG hA x j (by vjl_lia) hj.2, piv_eq hA j (by vjl_lia) hj.2]
    simp only [Int.toNat_natCast] at hpn ⊢
    exact ⟨T_nonneg (ent G) N (xf x) hsym hpos j.toNat (by vjl_lia),
      T_le_lead (ent G) N hsym hpos (xf x) b k.toNat j.toNat (by vjl_lia) (by vjl_lia) hpn⟩
  · intro j hj
    rw [mem_irange] at hj
    rw [pnorm_eq hG hA x k k0 kn, piv_eq hA k k0 kn] at hpn
    rw [wv_eq hA x j (by vjl_lia) hj.2, piv_eq hA j (by vjl_lia) hj.2, piv_eq hA (j - 1) (by vjl_lia) (by vjl_lia)]
    simp only [Int.toNat_natCast] at hpn ⊢
    have e := T_succ (ent G) N (xf x) hsym (j - 1).toNat (by vjl_lia) (hpos _ (by vjl_lia)).ne'
    rw [show (j - 1).toNat + 1 = j.toNat by vjl_lia] at e
    have h1 := T_le_lead (ent G) N hsym hpos (xf x) b k.toNat (j - 1).toNat (by vjl_lia) (by vjl_lia) hpn
    have h2 := T_nonneg (ent G) N (xf x) hsym hpos j.toNat (by vjl_lia)
    have h3 := hpos (j - 1).toNat (by vjl_lia)
    have h4 := hpos j.toNat (by vjl_lia)
    vjl_arith [e, mul_le_mul_of_nonneg_left h1 h4.le, mul_nonneg h3.le h2]
  · intro a ha c hc
    obtain ⟨a', rfl, ha'⟩ := nat_of_mem ha
    obtain ⟨c', rfl, hc'⟩ := nat_of_mem hc
    exact hb a' c' (by exact_mod_cast ha') (by exact_mod_cast hc')

theorem ectx_eb {A : List Int} {n b : Int} {x : List Int} {k : Int} (h : ECtx A n b x k) :
    ∃ G D M X, EB G A n b x k D M X ∧ 1 ≤ k := by
  obtain ⟨G, M, hG, hA, b0, bM, len, k1, kn, hpn⟩ := h
  exact ⟨G, _, M, _, eb_of hG hA b0 bM (by lia) (by lia) kn len hpn, k1⟩

theorem i64_of (e B : Int) (h : |e| ≤ B) (hB : 2 * B ≤ IntTy.i64.max) : I64 e := by
  exact i64_of_abs (h.trans (by have := (abs_nonneg e).trans h; lia))

theorem i64_of' (e B : Int) (h : |e| ≤ B) (hB : B ≤ IntTy.i64.max) : I64 e :=
  i64_of_abs (h.trans hB)

theorem i64_iff (e : Int) : I64 e ↔ IntTy.i64.min ≤ e ∧ e ≤ IntTy.i64.max := inRange_i64

section EBL

variable {G : List (List Int)} {A : List Int} {n b : Int} {x : List Int} {k D M X : Int}

theorem EB.alen (E : EB G A n b x k D M X) : (A.length : Int) = n * n := E.bar.1

theorem EB.D0 (E : EB G A n b x k D M X) : 0 ≤ D := le_trans (by vjl_arith [E.M1]) E.MD

theorem EB.XDM (E : EB G A n b x k D M X) : X ≤ D * M := by vjl_arith [E.nX, E.n1, E.X0]

theorem EB.DDM (E : EB G A n b x k D M X) : D * M ≤ D * D * M := by
  have := E.D0; have := E.M1; have := E.MD; vjl_arith

theorem EB.xj (E : EB G A n b x k D M X) (j : Int) (h1 : k + 1 ≤ j) (h2 : j ≤ n) : |x⟦j⟧| ≤ X :=
  E.coord j (mem_irange.mpr ⟨h1, h2⟩)

theorem EB.pv' (E : EB G A n b x k D M X) (i : Int) (h1 : 0 ≤ i) (h2 : i ≤ n) :
    1 ≤ piv A n i ∧ piv A n i ≤ D := E.pv i (mem_irange.mpr ⟨h1, h2⟩)

theorem EB.pvabs (E : EB G A n b x k D M X) (i : Int) (h1 : 0 ≤ i) (h2 : i ≤ n) : |piv A n i| ≤ D := by
  obtain ⟨p1, p2⟩ := E.pv' i h1 h2
  rw [abs_of_pos (by lia)]; exact p2

theorem EB.mulX (E : EB G A n b x k D M X) (a y : Int) (ha : |a| ≤ D) (hy : |y| ≤ X) : |a * y| ≤ D * X := by
  rw [abs_mul]; exact mul_le_mul ha hy (abs_nonneg _) E.D0

theorem EB.DX (E : EB G A n b x k D M X) : D * X ≤ D * D * M := by
  have := mul_le_mul_of_nonneg_left E.XDM E.D0; vjl_arith [show D * (D * M) = D * D * M by ring]

theorem EB.ax (E : EB G A n b x k D M X) (i t : Int) (h1 : 1 ≤ i) (h2 : i ≤ t) (h3 : t ≤ n) (h4 : k + 1 ≤ t) :
    |A⟦(i - 1) * n + t⟧ * x⟦t⟧| ≤ D * X :=
  E.mulX _ _ (E.en i (mem_irange.mpr ⟨h1, by lia⟩) t (mem_irange.mpr ⟨h2, h3⟩)) (E.xj t h4 h3)

theorem EB.lsumP_le (E : EB G A n b x k D M X) (i : Int) (h1 : 1 ≤ i) (h2 : k ≤ i) :
    ∀ d : ℕ, i + d ≤ n → |lsumP A n x i (i + d)| ≤ d * (D * X) := by
  intro d
  induction d with
  | zero => intro _; simp [lsumP, Vjl.irange_empty (a := i + 1) (b := i) (by lia)]
  | succ d ih =>
    intro hd
    unfold lsumP at ih ⊢
    rw [show i + ((d + 1 : ℕ) : Int) = i + d + 1 by push_cast; ring, sum_irange_snoc _ (by lia)]
    have := E.ax i (i + d + 1) h1 (by lia) (by lia) (by lia)
    have := ih (by lia)
    refine le_trans (abs_add_le _ _) ?_
    push_cast
    vjl_arith

theorem EB.lsumP_le' (E : EB G A n b x k D M X) (i t : Int) (h1 : 1 ≤ i) (h2 : k ≤ i) (h3 : i ≤ t) (h4 : t ≤ n) :
    |lsumP A n x i t| ≤ D * D * M := by
  have := E.lsumP_le i h1 h2 (t - i).toNat (by lia)
  rw [show i + ((t - i).toNat : Int) = t by lia] at this
  have hDX := mul_nonneg E.D0 E.X0
  have : ((t - i).toNat : Int) * (D * X) ≤ n * (D * X) := mul_le_mul_of_nonneg_right (by lia) hDX
  have : n * (D * X) ≤ D * D * M := by
    have := mul_le_mul_of_nonneg_left E.nX E.D0; grind
  vjl_arith

theorem EB.lsum_le (E : EB G A n b x k D M X) (i : Int) (h1 : 1 ≤ i) (h2 : k ≤ i) (h3 : i ≤ n) :
    |lsum A n x i| ≤ D * D * M := E.lsumP_le' i n h1 h2 h3 le_rfl

theorem EB.lsok (E : EB G A n b x k D M X) (i : Int) (h1 : 1 ≤ i) (h2 : k ≤ i) : LsOK A n x i := by
  intro t ht
  rw [mem_irange] at ht
  exact ⟨i64_of _ _ (le_trans (E.ax i t h1 (by lia) ht.2 (by lia)) E.DX) E.small,
    i64_of _ _ (E.lsumP_le' i t h1 h2 (by lia) ht.2) E.small⟩

theorem EB.wv_sq (E : EB G A n b x k D M X) (j : Int) (h1 : k + 1 ≤ j) (h2 : j ≤ n) :
    0 ≤ wv A n x j * wv A n x j ∧ wv A n x j * wv A n x j ≤ D * D * M := by
  have h := E.wsq j (mem_irange.mpr ⟨h1, h2⟩)
  obtain ⟨p1, p2⟩ := E.pv' j (by vjl_arith [E.k0]) h2
  obtain ⟨q1, q2⟩ := E.pv' (j - 1) (by vjl_arith [E.k0]) (by lia)
  refine ⟨mul_self_nonneg _, le_trans h ?_⟩
  have := E.b0; have := E.bM
  have : piv A n j * piv A n (j - 1) ≤ D * D := mul_le_mul p2 q2 (by lia) E.D0
  vjl_arith

theorem EB.wv_abs (E : EB G A n b x k D M X) (j : Int) (h1 : k + 1 ≤ j) (h2 : j ≤ n) :
    |wv A n x j| ≤ D * D * M := by
  obtain ⟨-, h⟩ := E.wv_sq j h1 h2
  rw [← abs_mul_abs_self] at h
  by_contra hc; push Not at hc
  have : 1 ≤ D * D * M := by have := E.M1; have := E.MD; vjl_arith
  vjl_arith [abs_nonneg (wv A n x j)]

theorem EB.pn' (E : EB G A n b x k D M X) (j : Int) (h1 : k ≤ j) (h2 : j ≤ n) :
    0 ≤ pnorm A n x j ∧ pnorm A n x j ≤ piv A n j * b := E.pn j (mem_irange.mpr ⟨h1, h2⟩)

theorem EB.pnD (E : EB G A n b x k D M X) (j : Int) (h1 : k ≤ j) (h2 : j ≤ n) :
    0 ≤ pnorm A n x j ∧ pnorm A n x j ≤ D * M := by
  obtain ⟨a, c⟩ := E.pn' j h1 h2
  obtain ⟨-, p2⟩ := E.pv' j (by vjl_arith [E.k0]) h2
  have := E.b0; have := E.bM; have := E.D0
  exact ⟨a, le_trans c (mul_le_mul p2 E.bM E.b0 E.D0)⟩

end EBL

theorem pnorm_step (A : List Int) (n : Int) (x : List Int) (j : Int) (h2 : j ≤ n) :
    pnorm A n x (j - 1) = (piv A n (j - 1) * pnorm A n x j + wv A n x j * wv A n x j).tdiv (piv A n j) := by
  unfold pnorm
  rw [show (n - (j - 1)).toNat = (n - j).toNat + 1 by lia, pnormAux]
  rw [show n - (((n - j).toNat : Int) + 1) = j - 1 by lia, show n - ((n - j).toNat : Int) = j by lia]

theorem fdiv_abs (a d : ℤ) (hd : 1 ≤ d) : |a.fdiv d| ≤ |a| := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ (by lia)]; exact Int.abs_ediv_le_abs _ _

theorem pnorm_top (A : List Int) (n : Int) (x : List Int) : pnorm A n x n = 0 := by
  simp [pnorm, pnormAux]


theorem _root_.IsometryBacktrack.partial_norm.proof : IsometryBacktrack.partial_norm.Obligations := by
  vjl_auto2
  all_goals obtain ⟨b, hc⟩ := ‹∃ b, ECtx _ _ b _ _›; eb_of_ctx
  case «partial_norm.entry.inv.loop1.1» => exact E.kn
  case «partial_norm.entry.inv.loop1.3» => exact (pnorm_top _ _ _).symm
  case «partial_norm.loop1.pre.pivot.3» | «partial_norm.loop1.pre.level_sum.3» | «partial_norm.loop1.pre.pivot.2.3» |
      «partial_norm.loop1.pre.pivot.3.3» => exact E.alen
  case «partial_norm.loop1.bounds.st[j]» => exact ⟨by vjl_lia, by vjl_arith [E.len]⟩
  case «partial_norm.loop1.pre.pivot.1» => vjl_lia
  case «partial_norm.loop1.overflow.mul(res,st,j)» =>
    exact i64_of _ _ (le_trans (E.mulX _ _ (E.pvabs j (by vjl_lia) (by vjl_lia)) (E.xj j (by vjl_lia) (by vjl_lia))) E.DX)
      E.small
  case «partial_norm.loop1.pre.level_sum.4» => exact E.len
  case «partial_norm.loop1.pre.level_sum.5» => exact E.lsok j (by vjl_lia) (by vjl_lia)
  case «partial_norm.loop1.overflow.add(res,st,j)» =>
    have := E.wv_abs j (by vjl_lia) (by vjl_lia)
    exact i64_of _ _ this E.small
  case «partial_norm.loop1.overflow.mul(res,P)» =>
    have hP := E.pnD j (by vjl_lia) (by vjl_lia)
    have hq := E.pv' (j - 1) (by vjl_lia) (by vjl_lia)
    refine i64_of _ (D * (D * M)) ?_ (by vjl_arith [E.small])
    rw [abs_of_nonneg (by vjl_arith)]
    exact mul_le_mul hq.2 hP.2 hP.1 E.D0
  case «partial_norm.loop1.overflow.mul(res,st,j).2» =>
    have hw := E.wv_sq j (by vjl_lia) (by vjl_lia)
    show IntTy.i64.InRange (wv A n st j * wv A n st j)
    exact i64_of _ _ (by rw [abs_of_nonneg hw.1]; exact hw.2) E.small
  case «partial_norm.loop1.overflow.add(res,P,st)» =>
    have hw := E.wv_sq j (by vjl_lia) (by vjl_lia)
    have hP := E.pnD j (by vjl_lia) (by vjl_lia)
    have hq := E.pv' (j - 1) (by vjl_lia) (by vjl_lia)
    have h1 : piv A n (j - 1) * pnorm A n st j ≤ D * (D * M) := mul_le_mul hq.2 hP.2 hP.1 E.D0
    have h2 : 0 ≤ piv A n (j - 1) * pnorm A n st j := by vjl_arith
    show IntTy.i64.InRange (piv A n (j - 1) * pnorm A n st j + wv A n st j * wv A n st j)
    rw [inRange_i64]; constructor <;> vjl_arith [E.small]
  case «partial_norm.loop1.div(res,P,st)» =>
    have hp := E.pv' j (by vjl_lia) (by vjl_lia)
    refine ⟨by vjl_lia, ?_⟩
    rw [show piv A n j * st⟦j⟧ + lsum A n st j = wv A n st j from rfl, ← pnorm_step _ _ _ _ (by vjl_lia)]
    have := E.pnD (j - 1) (by vjl_lia) (by vjl_lia)
    exact i64_of _ _ (by rw [abs_of_nonneg this.1]; exact le_trans this.2 E.DDM) E.small
  case «partial_norm.loop1.inv.loop1.3» =>
    exact (pnorm_step _ _ _ _ (by vjl_lia)).symm

theorem kv_bounds {G : List (List Int)} {A : List Int} {n b : Int} {x : List Int} {k D M X : Int}
    (E : EB G A n b x k D M X) (hk1 : 1 ≤ k) :
    0 ≤ b * piv A n k - pnorm A n x k ∧ b * piv A n k - pnorm A n x k ≤ D * M ∧
      0 ≤ piv A n (k - 1) * (b * piv A n k - pnorm A n x k) ∧
        piv A n (k - 1) * (b * piv A n k - pnorm A n x k) ≤ D * D * M := by
  have hp := E.pv' k (by lia) E.kn
  have hq := E.pv' (k - 1) (by lia) (by vjl_arith [E.kn])
  have hP := E.pn' k le_rfl E.kn
  have hb0 := E.b0; have hbM := E.bM; have hD := E.D0
  have h1 : 0 ≤ b * piv A n k - pnorm A n x k := by grind
  have h2 : b * piv A n k - pnorm A n x k ≤ D * M := by nlinarith
  refine ⟨h1, h2, by vjl_arith, ?_⟩
  have := mul_le_mul hq.2 h2 h1 hD
  vjl_arith [show D * (D * M) = D * D * M by ring]

theorem sqrt_le_self (K : ℤ) (h : 0 ≤ K) : 0 ≤ Int.sqrt K ∧ Int.sqrt K ≤ K := by
  obtain ⟨h0, h1, -⟩ := sqrt_facts K h
  refine ⟨h0, ?_⟩
  rcases (show Int.sqrt K = 0 ∨ 1 ≤ Int.sqrt K by lia) with e | e
  · lia
  · vjl_arith

theorem _root_.IsometryBacktrack.level_range.proof : IsometryBacktrack.level_range.Obligations := by
  vjl_auto2
  all_goals eb_of_ctx
  all_goals try first
    | exact hk1
    | exact E.kn
    | exact E.alen
    | exact E.len
    | exact E.lsok k hk1 le_rfl
    | exact ⟨b, hc0⟩
    | (have := E.kn; vjl_lia)
    | (have := E.kn; simp only [Obl, inRange_i64] at *; vjl_lia)
  case «level_range.entry.overflow.mul(b,res)» =>
    have := E.pvabs k (by vjl_lia) E.kn
    refine i64_of _ (D * D * M) ?_ E.small
    rw [abs_mul, abs_of_nonneg E.b0]
    have := mul_le_mul E.bM this (abs_nonneg _) (by vjl_arith [E.M1])
    vjl_arith [E.DDM, show M * D = D * M by ring]
  case «level_range.entry.overflow.sub(b,res)» =>
    obtain ⟨h1, h2, -⟩ := kv_bounds E hk1
    exact i64_of _ (D * D * M) (by rw [abs_of_nonneg h1]; vjl_arith [E.DDM]) E.small
  case «level_range.entry.overflow.mul(res,b)» =>
    obtain ⟨-, -, h3, h4⟩ := kv_bounds E hk1
    exact i64_of _ (D * D * M) (by rw [abs_of_nonneg h3]; exact h4) E.small
  case «level_range.entry.post(1,0)» =>
    have h : Kv A n b st k < 0 := ‹_›
    show (1, 0, ()) = (loA A n b st k, hiA A n b st k, ())
    rw [loA, hiA, ite_eq_left h, ite_eq_left h]
  case «level_range.entry.pre.isqrt» =>
    obtain ⟨-, -, -, h4⟩ := kv_bounds E hk1
    have := E.small
    vjl_lia
  all_goals obtain ⟨-, -, h3, h4⟩ := kv_bounds E hk1
  all_goals obtain ⟨r0, rK⟩ := sqrt_le_self _ h3
  all_goals have hs := E.lsum_le k hk1 le_rfl E.kn
  all_goals have hp := E.pv' k (by vjl_lia) E.kn
  all_goals have hsm := E.small
  case «level_range.entry.overflow.add(res)» =>
    exact i64_of' _ (D * D * M + D * D * M) (le_trans (abs_add_le _ _) (by rw [abs_of_nonneg r0]; vjl_arith)) (by vjl_arith)
  case «level_range.entry.overflow.sub(res)» =>
    exact i64_of' _ (D * D * M + D * D * M) (le_trans (abs_sub _ _) (by rw [abs_of_nonneg r0]; vjl_arith)) (by vjl_arith)
  case «level_range.entry.div(res)» =>
    refine ⟨by vjl_lia, i64_of' _ (D * D * M + D * D * M) (le_trans (fdiv_abs _ _ hp.1) (le_trans (abs_add_le _ _) ?_)) (by vjl_arith)⟩
    rw [abs_of_nonneg r0]; vjl_arith
  case «level_range.entry.div(res).2» =>
    refine ⟨by vjl_lia, i64_of' _ (D * D * M + D * D * M) (le_trans (fdiv_abs _ _ hp.1) (le_trans (abs_sub _ _) ?_)) (by vjl_arith)⟩
    rw [abs_of_nonneg r0]; vjl_arith
  case «level_range.entry.overflow.neg(res)» =>
    have := fdiv_abs (Int.sqrt (piv A n (k - 1) * (b * piv A n k - pnorm A n st k)) + lsum A n st k) _ hp.1
    have := abs_add_le (Int.sqrt (piv A n (k - 1) * (b * piv A n k - pnorm A n st k))) (lsum A n st k)
    rw [abs_of_nonneg r0] at this
    refine i64_of' _ (D * D * M + D * D * M) ?_ (by vjl_arith)
    rw [abs_neg]; vjl_arith
  case «level_range.entry.post(_,_)» =>
    have h : ¬ Kv A n b st k < 0 := ‹_›
    show _ = (loA A n b st k, hiA A n b st k, ())
    rw [loA, hiA, ite_eq_right h, ite_eq_right h]
    rfl


theorem Agree.mono {x y : List Int} {a c a' c' : Int} (h : Agree x y a c) (h1 : a ≤ a') (h2 : c' ≤ c) :
    Agree x y a' c' := fun t ht => by rw [mem_irange] at ht; exact h t (mem_irange.mpr ⟨by lia, by lia⟩)

theorem Agree.symm {x y : List Int} {a c : Int} (h : Agree x y a c) : Agree y x a c := fun t ht => (h t ht).symm

theorem Agree.trans {x y z : List Int} {a c : Int} (h : Agree x y a c) (h' : Agree y z a c) : Agree x z a c :=
  fun t ht => (h t ht).trans (h' t ht)

theorem agree_set (st : List Int) (p v a c : Int) (hp : 1 ≤ p) (ha : p < a) : Agree st⟦p ↦ v⟧ st a c :=
  fun t ht => by rw [mem_irange] at ht; exact idx_iset_ne hp (by lia) (by lia)

theorem lsumP_congr (A : List Int) (n : Int) {x y : List Int} (k t : Int) (h : Agree x y (k + 1) t) :
    lsumP A n x k t = lsumP A n y k t := by
  unfold lsumP; congr 1; exact List.map_congr_left fun i hi => by rw [h i hi]

theorem lsum_congr (A : List Int) (n : Int) {x y : List Int} (k : Int) (h : Agree x y (k + 1) n) :
    lsum A n x k = lsum A n y k := lsumP_congr A n k n h

theorem wv_congr (A : List Int) (n : Int) {x y : List Int} (j : Int) (h : Agree x y j n) (hj : j ≤ n) :
    wv A n x j = wv A n y j := by
  unfold wv; rw [h j (mem_irange.mpr ⟨le_rfl, hj⟩), lsum_congr A n j (h.mono (by lia) le_rfl)]

theorem pnormAux_congr (A : List Int) (n : Int) {x y : List Int} : ∀ d : ℕ, 1 ≤ n - d + 1 →
    Agree x y (n - d + 1) n → pnormAux A n x d = pnormAux A n y d := by
  intro d
  induction d with
  | zero => intro _ _; rfl
  | succ d ih =>
    intro h0 h
    unfold pnormAux
    rw [ih (by lia) (h.mono (by lia) le_rfl), wv_congr A n (n - d) (h.mono (by lia) le_rfl) (by lia)]

theorem pnorm_congr (A : List Int) (n : Int) {x y : List Int} (k : Int) (hk : 0 ≤ k) (h : Agree x y (k + 1) n) :
    pnorm A n x k = pnorm A n y k := by
  unfold pnorm
  by_cases hkn : k ≤ n
  · exact pnormAux_congr A n _ (by lia) (h.mono (by lia) le_rfl)
  · rw [show (n - k).toNat = 0 by lia]; rfl

theorem Kv_congr (A : List Int) (n b : Int) {x y : List Int} (k : Int) (hk : 0 ≤ k) (h : Agree x y (k + 1) n) :
    Kv A n b x k = Kv A n b y k := by unfold Kv; rw [pnorm_congr A n k hk h]

theorem loA_congr (A : List Int) (n b : Int) {x y : List Int} (k : Int) (hk : 0 ≤ k) (h : Agree x y (k + 1) n) :
    loA A n b x k = loA A n b y k := by unfold loA; rw [Kv_congr A n b k hk h, lsum_congr A n k h]

theorem hiA_congr (A : List Int) (n b : Int) {x y : List Int} (k : Int) (hk : 0 ≤ k) (h : Agree x y (k + 1) n) :
    hiA A n b x k = hiA A n b y k := by unfold hiA; rw [Kv_congr A n b k hk h, lsum_congr A n k h]

theorem lo_le_hi (A : List Int) (n b : Int) (x : List Int) (k : Int) (hp : 1 ≤ piv A n k) :
    loA A n b x k ≤ hiA A n b x k + 1 := by
  unfold loA hiA
  split_ifs with hK
  · lia
  · have K0 : 0 ≤ Kv A n b x k := by lia
    obtain ⟨r0, -, -⟩ := sqrt_facts _ K0
    set r := Int.sqrt (Kv A n b x k)
    set s := lsum A n x k
    set D := piv A n k
    rw [Int.fdiv_eq_ediv_of_nonneg _ (by lia), Int.fdiv_eq_ediv_of_nonneg _ (by lia)]
    have e1 := Int.lt_ediv_add_one_mul_self (r + s) (show 0 < D by lia)
    have e2 := Int.lt_ediv_add_one_mul_self (r - s) (show 0 < D by lia)
    have : 0 < ((r + s) / D + (r - s) / D + 2) * D := by grind
    have := (pos_iff_pos_of_mul_pos this).mpr (by lia)
    lia

theorem level_eqs {G : List (List Int)} {A : List Int} {N : ℕ} {M : Int} (hG : GramB G N M) (hA : BarOK G N A)
    (x : List Int) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ N) :
    wv A N x k = W (ent G) N (xf x) (k - 1).toNat ∧ piv A N k = lead (ent G) ((k - 1).toNat + 1) ∧
      piv A N (k - 1) = lead (ent G) (k - 1).toNat ∧ pnorm A N x k = T (ent G) N (xf x) ((k - 1).toNat + 1) ∧
      pnorm A N x (k - 1) = T (ent G) N (xf x) (k - 1).toNat := by
  have e1 := wv_eq hA x k h1 h2
  have e2 := piv_eq hA k (by lia) h2
  have e3 := piv_eq hA (k - 1) (by lia) (by lia)
  have e4 := pnorm_eq hG hA x k (by lia) h2
  have e5 := pnorm_eq hG hA x (k - 1) (by lia) (by lia)
  simp only [Int.toNat_natCast] at e1 e4 e5
  rw [show (k - 1).toNat + 1 = k.toNat by lia]
  exact ⟨e1, e2, e3, e4, e5⟩

theorem range_complete {G : List (List Int)} {A : List Int} {n b M : Int} (hG : GramB G n M) (hA : BarOK G n A)
    (v : List Int) (hv : Short G n b v) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ n) :
    ¬ Kv A n b v k < 0 ∧ loA A n b v k ≤ v⟦k⟧ ∧ v⟦k⟧ ≤ hiA A n b v k := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by lia⟩
  have hsym : ∀ a c, a < N → c < N → ent G a c = ent G c a := by simpa using hG.gram.symm
  have hpos : ∀ m ≤ N, 0 < lead (ent G) m := by simpa using hG.gram.lead_pos
  have hT : T (ent G) N (xf v) 0 ≤ b := by rw [← formL_eq]; exact hv.2.2
  have hw := W_sq_le (ent G) N (xf v) hsym hpos b hT (k - 1).toNat (by lia)
  obtain ⟨e1, e2, e3, e4, -⟩ := level_eqs hG hA v k h1 h2
  have hD : 0 < piv A N k := by rw [e2]; exact hpos _ (by lia)
  have hw' : (piv A N k * v⟦k⟧ + lsum A N v k) ^ 2 ≤ Kv A N b v k := by
    show wv A N v k ^ 2 ≤ piv A N (k - 1) * (b * piv A N k - pnorm A N v k)
    rw [e1, e2, e3, e4]; exact hw
  have K0 : 0 ≤ Kv A N b v k := le_trans (sq_nonneg _) hw'
  obtain ⟨r0, -, rlt⟩ := sqrt_facts _ K0
  have := enum_range (piv A N k) (lsum A N v k) (Int.sqrt (Kv A N b v k)) v⟦k⟧ (Kv A N b v k) hD r0 hw'
    (by grind)
  unfold loA hiA
  rw [ite_eq_right (by lia), ite_eq_right (by lia)]
  exact ⟨by lia, this⟩

theorem range_sound {G : List (List Int)} {A : List Int} {n b M : Int} (hG : GramB G n M) (hA : BarOK G n A)
    (x : List Int) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ n) (hlo : loA A n b x k ≤ x⟦k⟧) (hhi : x⟦k⟧ ≤ hiA A n b x k) :
    pnorm A n x (k - 1) ≤ piv A n (k - 1) * b := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by lia⟩
  have hsym : ∀ a c, a < N → c < N → ent G a c = ent G c a := by simpa using hG.gram.symm
  have hpos : ∀ m ≤ N, 0 < lead (ent G) m := by simpa using hG.gram.lead_pos
  unfold loA at hlo
  unfold hiA at hhi
  split_ifs at hlo hhi with hK
  · lia
  have K0 : 0 ≤ Kv A N b x k := by lia
  obtain ⟨r0, rr, -⟩ := sqrt_facts _ K0
  obtain ⟨e1, e2, e3, e4, e5⟩ := level_eqs hG hA x k h1 h2
  have hD : 0 < piv A N k := by rw [e2]; exact hpos _ (by lia)
  obtain ⟨a1, a2⟩ := IsoMath.range_sound _ _ _ _ hD hlo hhi
  have hw : wv A N x k ^ 2 ≤ piv A N (k - 1) * (b * piv A N k - pnorm A N x k) := by
    show (piv A N k * x⟦k⟧ + lsum A N x k) ^ 2 ≤ Kv A N b x k
    vjl_arith
  rw [e1, e2, e3, e4] at hw
  have := T_le_of_W (ent G) N (xf x) hsym hpos b (k - 1).toNat (by lia) hw
  rw [e5, e3]; exact this

theorem Bef_split (n : Int) (v x : List Int) (k : Int) (hk : k ≤ n) :
    Bef n v x k ↔ Bef n v x (k + 1) ∨ (Agree v x (k + 1) n ∧ v⟦k⟧ < x⟦k⟧) := by
  constructor
  · rintro ⟨i, hi, ha, hl⟩
    rw [mem_irange] at hi
    rcases (show i = k ∨ k + 1 ≤ i by lia) with rfl | h
    · exact Or.inr ⟨ha, hl⟩
    · exact Or.inl ⟨i, mem_irange.mpr ⟨h, hi.2⟩, ha, hl⟩
  · rintro (⟨i, hi, ha, hl⟩ | ⟨ha, hl⟩)
    · rw [mem_irange] at hi; exact ⟨i, mem_irange.mpr ⟨by lia, hi.2⟩, ha, hl⟩
    · exact ⟨k, mem_irange.mpr ⟨le_rfl, hk⟩, ha, hl⟩

theorem Bef_top (n : Int) (v x : List Int) : ¬ Bef n v x (n + 1) := by
  rintro ⟨i, hi, -⟩; rw [mem_irange] at hi; lia

theorem Bef_congr (n : Int) (v : List Int) {x y : List Int} (k : Int) (h : Agree x y k n) :
    Bef n v x k ↔ Bef n v y k := by
  constructor <;> rintro ⟨i, hi, ha, hl⟩ <;> rw [mem_irange] at hi <;>
    refine ⟨i, mem_irange.mpr hi, fun t ht => ?_, ?_⟩
  · rw [ha t ht, h t ((mem_irange.mp ht) |> fun h' => mem_irange.mpr ⟨by lia, h'.2⟩)]
  · rw [← h i (mem_irange.mpr hi)]; exact hl
  · rw [ha t ht, ← h t ((mem_irange.mp ht) |> fun h' => mem_irange.mpr ⟨by lia, h'.2⟩)]
  · rw [h i (mem_irange.mpr hi)]; exact hl

theorem not_Bef (n : Int) (v x : List Int) (k : Int) (h : Agree v x k n) : ¬ Bef n v x k := by
  rintro ⟨i, hi, -, hl⟩; rw [h i hi] at hl; lia

theorem chunk_congr (st st' : List Int) (n p : Int) (h : ∀ i ∈ irange 1 n, st'⟦n * p + i⟧ = st⟦n * p + i⟧) :
    chunk st' n p = chunk st n p := List.map_congr_left fun i hi => h i hi

theorem foundL_set (st : List Int) (n p v : Int) (hn : 1 ≤ n) (hp1 : 1 ≤ p) (hp : p ≤ n) :
    foundL st⟦p ↦ v⟧ n = foundL st n := by
  unfold foundL
  rw [List.length_set]
  exact List.map_congr_left fun q hq => chunk_congr _ _ _ _ fun i hi => by
    rw [mem_irange] at hq hi
    exact idx_iset_ne hp1 (by vjl_arith) (by vjl_arith)

theorem foundL_nil (st : List Int) (n : Int) (h : (st.length : Int) = n) : foundL st n = [] := by
  unfold foundL; rw [h, sub_self, Int.zero_ediv, Vjl.irange_empty (a := 1) (b := 0) (by decide)]; rfl


theorem foundL_push (st st' : List Int) (n : Int) (hn : 1 ≤ n) (hlen : n ≤ st.length)
    (hb : ((st.length : Int) - n) % n = 0) (hl : (st'.length : Int) = st.length + n)
    (hag : Agree st' st 1 st.length) (hp : ∀ t ∈ irange 1 n, st'⟦st.length + t⟧ = st⟦t⟧) :
    foundL st' n = foundL st n ++ [xs st n] := by
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero hb
  have hc0 : 0 ≤ c := by vjl_arith
  have e1 : ((st.length : Int) - n) / n = c := by rw [hc]; exact Int.mul_ediv_cancel_left _ (by lia)
  have e2 : ((st'.length : Int) - n) / n = c + 1 := by
    rw [hl, show (st.length : Int) + n - n = n * (c + 1) by grind]; exact Int.mul_ediv_cancel_left _ (by lia)
  unfold foundL
  rw [e1, e2, Vjl.irange_snoc (a := 1) (b := c) (by lia), List.map_append, List.map_singleton]
  congr 1
  · exact List.map_congr_left fun q hq => chunk_congr _ _ _ _ fun i hi => by
      rw [mem_irange] at hq hi
      exact hag _ (mem_irange.mpr ⟨by vjl_arith, by vjl_arith⟩)
  · unfold chunk xs
    congr 1
    exact List.map_congr_left fun i hi => by
      rw [show n * (c + 1) + i = (st.length : Int) + i by grind]; exact hp i hi

theorem meas3 (a c : ℕ) : Measure.Lt [0, a, c] [0, a] :=
  ⟨by simp [Measure.maxLength], Or.inr ⟨rfl, Or.inr ⟨rfl, trivial⟩⟩⟩


theorem muE_eq (st : List Int) (n k : Int) (h : k ≤ n) : muE st n k = SB st k n + enumerationRadix ^ k.toNat := by
  unfold muE SB; rw [ite_eq_right (by lia)]

theorem SB_cons (st : List Int) (k n : Int) (h : k ≤ n) :
    SB st k n = (IntTy.i64.max - st⟦k⟧).toNat * enumerationRadix ^ k.toNat + SB st (k + 1) n := by
  unfold SB; rw [irange_cons h]; rfl

theorem SB_congr {x y : List Int} (k n : Int) (h : Agree x y k n) : SB x k n = SB y k n := by
  unfold SB; congr 1; exact List.map_congr_left fun j hj => by rw [h j hj]

private theorem radix_power_pos (k : ℕ) : 0 < enumerationRadix ^ k := pow_pos (by decide) k

theorem muE_up (st st' : List Int) (n k : Int) (hk : 0 ≤ k) (hkn : k + 1 ≤ n) (hag : Agree st' st (k + 1 + 1) n)
    (hv : st'⟦k + 1⟧ = st⟦k + 1⟧ + 1) (hz : st'⟦k + 1⟧ ≤ IntTy.i64.max) :
    muE st' n (k + 1) < muE st n k := by
  rw [muE_eq _ _ _ hkn, muE_eq _ _ _ (by lia), SB_cons st' (k + 1) n hkn, SB_cons st k n (by lia),
    SB_cons st (k + 1) n hkn, SB_congr _ _ hag]
  rw [show (k + 1).toNat = k.toNat + 1 by lia, pow_succ]
  have hB := radix_power_pos k.toNat
  have e : (IntTy.i64.max - st'⟦k + 1⟧).toNat + 1 = (IntTy.i64.max - st⟦k + 1⟧).toNat := by lia
  rw [← e]
  grind

theorem muE_top (st st' : List Int) (n : Int) : muE st' n (n + 1) < muE st n n := by
  rw [muE_eq _ _ _ le_rfl, muE, ite_eq_left (by lia)]
  exact Nat.add_pos_right _ (radix_power_pos n.toNat)

theorem muE_down (st st' : List Int) (n k : Int) (hk : 2 ≤ k) (hkn : k ≤ n) (hag : Agree st' st k n)
    (hz : IntTy.i64.min ≤ st'⟦k - 1⟧) : muE st' n (k - 1) < muE st n k := by
  rw [muE_eq _ _ _ (by lia), muE_eq _ _ _ hkn, SB_cons st' (k - 1) n (by lia), show k - 1 + 1 = k by ring,
    SB_congr _ _ hag]
  rw [show k.toNat = (k - 1).toNat + 1 by lia, pow_succ]
  have room : (IntTy.i64.max - st'⟦k - 1⟧).toNat + 1 < enumerationRadix := by
    change _ < 2 ^ 64 + 1
    lia
  nlinarith only [Nat.mul_lt_mul_of_pos_right room (radix_power_pos (k - 1).toNat)]

theorem agree_split {v x : List Int} {a c : Int} (h : a ≤ c) :
    Agree v x a c ↔ v⟦a⟧ = x⟦a⟧ ∧ Agree v x (a + 1) c := by
  constructor
  · intro hg; exact ⟨hg a (mem_irange.mpr ⟨le_rfl, h⟩), hg.mono (by lia) le_rfl⟩
  · rintro ⟨h1, h2⟩ t ht
    rw [mem_irange] at ht
    rcases (show t = a ∨ a + 1 ≤ t by lia) with rfl | h'
    · exact h1
    · exact h2 t (mem_irange.mpr ⟨h', ht.2⟩)

theorem agree_nil (v x : List Int) (a c : Int) (h : c < a) : Agree v x a c := fun t ht => by
  rw [mem_irange] at ht; lia

theorem complete_at {G : List (List Int)} {A : List Int} {n b M : Int} (hG : GramB G n M) (hA : BarOK G n A)
    {v st : List Int} (hv : Short G n b v) (j : Int) (h1 : 1 ≤ j) (h2 : j ≤ n) (hag : Agree v st (j + 1) n) :
    loA A n b st j ≤ v⟦j⟧ ∧ v⟦j⟧ ≤ hiA A n b st j := by
  obtain ⟨-, a, c⟩ := range_complete hG hA v hv j h1 h2
  rw [loA_congr A n b j (by lia) hag, hiA_congr A n b j (by lia) hag] at *
  exact ⟨a, c⟩

theorem eq_xs {v st : List Int} {n : Int} (hn : 0 ≤ n) (hl : (v.length : Int) = n) :
    v = xs st n ↔ Agree v st 1 n := by
  constructor
  · rintro rfl t ht; rw [mem_irange] at ht; unfold xs; rw [idx_map_irange _ ht.1 ht.2]
  · intro h
    apply list_ext_idx (by rw [xs]; have := length_map_irange (fun t => st⟦t⟧) hn; lia)
    intro t h1 h2
    unfold xs; rw [idx_map_irange _ h1 (by lia)]; exact h t (mem_irange.mpr ⟨h1, by lia⟩)

theorem EnumLoop.eb {G : List (List Int)} {A : List Int} {n b k : Int} {st : List Int}
    (L : EnumLoop G A n b k st) (hk : k ≤ n) (k0 : 0 ≤ k) (hk' : pnorm A n st k ≤ piv A n k * b) :
    ∃ D M X, EB G A n b st k D M X := by
  obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
  exact ⟨_, _, _, eb_of hG hA b0 bM L.n1 k0 hk L.len hk'⟩

theorem enum_pop {G : List (List Int)} {A : List Int} {n b k : Int} {st : List Int}
    (L : EnumLoop G A n b k st) (hk : k + 1 ≤ n) (hhi : hiA A n b st k < st⟦k⟧) :
    EnumLoop G A n b (k + 1)
      st⟦k ↦ 0⟧⟦k + 1 ↦ st⟦k ↦ 0⟧⟦k + 1⟧ + 1⟧ := by
  obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
  have k1 := L.klo
  set st1 := st⟦k ↦ 0⟧
  set st' := st1⟦k + 1 ↦ st1⟦k + 1⟧ + 1⟧
  have hl1 : st1.length = st.length := List.length_set ..
  have hl' : st'.length = st.length := by simp [st', st1]
  have e1 : st1⟦k + 1⟧ = st⟦k + 1⟧ := idx_iset_ne k1 (by lia) (by lia)
  have e2 : st'⟦k + 1⟧ = st⟦k + 1⟧ + 1 := by
    rw [idx_iset_self (by lia) (by rw [hl1]; vjl_arith [L.len]), e1]
  have ag : Agree st' st (k + 1 + 1) n :=
    (agree_set st1 (k + 1) _ (k + 1 + 1) n (by lia) (by lia)).trans (agree_set st k 0 (k + 1 + 1) n k1 (by lia))
  obtain ⟨D, M', X, E⟩ := L.eb (by lia) (by lia) (L.pn (by lia))
  have habove := L.above (k + 1) (mem_irange.mpr ⟨le_rfl, hk⟩)
  refine ⟨L.ctx, L.n1, by lia, by lia, by rw [hl']; exact L.len, by rw [hl']; exact L.blocks, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [pnorm_congr A n (k + 1) (by lia) ag]
    exact (E.pn' (k + 1) (by lia) hk).2
  · intro j hj
    rw [mem_irange] at hj
    rw [loA_congr A n b j (by lia) (ag.mono (by lia) le_rfl), hiA_congr A n b j (by lia) (ag.mono (by lia) le_rfl),
      ag j (mem_irange.mpr hj)]
    exact L.above j (mem_irange.mpr ⟨by lia, hj.2⟩)
  · intro _
    rw [loA_congr A n b (k + 1) (by lia) ag, hiA_congr A n b (k + 1) (by lia) ag, e2]
    exact ⟨by grind, by grind⟩
  · intro v
    rw [show st' = st⟦k ↦ 0⟧⟦k + 1 ↦ st1⟦k + 1⟧ + 1⟧ from rfl,
      foundL_set _ n _ _ L.n1 (by lia) hk, foundL_set _ n _ _ L.n1 k1 (by lia), L.mem v]
    constructor
    · rintro ⟨hv, h | h⟩
      · lia
      refine ⟨hv, Or.inr ?_⟩
      rw [Bef_split n v st k (by lia), Bef_split n v st (k + 1) hk] at h
      rw [Bef_split n v st' (k + 1) hk, Bef_congr n v (k + 1 + 1) (ag.mono le_rfl le_rfl), e2]
      rcases h with (h | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact Or.inl h
      · exact Or.inr ⟨(Agree.trans h1 ag.symm), by lia⟩
      · rw [agree_split hk] at h1
        exact Or.inr ⟨h1.2.trans ag.symm, by lia⟩
    · rintro ⟨hv, h | h⟩
      · lia
      refine ⟨hv, Or.inr ?_⟩
      rw [Bef_split n v st' (k + 1) hk, Bef_congr n v (k + 1 + 1) (ag.mono le_rfl le_rfl), e2] at h
      rw [Bef_split n v st k (by lia), Bef_split n v st (k + 1) hk]
      rcases h with h | ⟨h1, h2⟩
      · exact Or.inl (Or.inl h)
      · have h1' : Agree v st (k + 1 + 1) n := h1.trans ag
        rcases (show v⟦k + 1⟧ < st⟦k + 1⟧ ∨ v⟦k + 1⟧ = st⟦k + 1⟧ by lia) with h3 | h3
        · exact Or.inl (Or.inr ⟨h1', h3⟩)
        · have hag : Agree v st (k + 1) n := (agree_split hk).mpr ⟨h3, h1'⟩
          have := complete_at hG hA hv k k1 (by lia) hag
          exact Or.inr ⟨hag, by lia⟩
  · rw [show st' = st⟦k ↦ 0⟧⟦k + 1 ↦ st1⟦k + 1⟧ + 1⟧ from rfl,
      foundL_set _ n _ _ L.n1 (by lia) hk, foundL_set _ n _ _ L.n1 k1 (by lia)]
    exact L.nodup

theorem enum_top {G : List (List Int)} {A : List Int} {n b k : Int} {st : List Int}
    (L : EnumLoop G A n b k st) (hk : k ≤ n) (hk' : ¬ k + 1 ≤ n) (hhi : hiA A n b st k < st⟦k⟧) :
    EnumLoop G A n b (k + 1) st⟦k ↦ 0⟧ := by
  obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
  have k1 := L.klo
  have hl : (st⟦k ↦ 0⟧).length = st.length := List.length_set ..
  refine ⟨L.ctx, L.n1, by lia, by lia, by rw [hl]; exact L.len, by rw [hl]; exact L.blocks,
    fun h => absurd h hk', fun j hj => by rw [mem_irange] at hj; lia, fun h => absurd h hk', ?_, ?_⟩
  · intro v
    rw [foundL_set _ n _ _ L.n1 k1 hk, L.mem v]
    constructor
    · rintro ⟨hv, -⟩; exact ⟨hv, Or.inl (by lia)⟩
    · rintro ⟨hv, -⟩
      refine ⟨hv, Or.inr ((Bef_split n v st k hk).mpr (Or.inr ?_))⟩
      have hag : Agree v st (k + 1) n := agree_nil _ _ _ _ (by lia)
      have := complete_at hG hA hv k k1 hk hag
      exact ⟨hag, by lia⟩
  · rw [foundL_set _ n _ _ L.n1 k1 hk]; exact L.nodup

theorem enum_down {G : List (List Int)} {A : List Int} {n b k : Int} {st : List Int}
    (L : EnumLoop G A n b k st) (hk : k ≤ n) (hk1 : ¬ k = 1) (hhi : st⟦k⟧ ≤ hiA A n b st k) :
    EnumLoop G A n b (k - 1) st⟦k - 1 ↦ loA A n b st (k - 1)⟧ := by
  obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
  have k1 := L.klo
  set st' := st⟦k - 1 ↦ loA A n b st (k - 1)⟧
  have hl : st'.length = st.length := List.length_set ..
  have ag : Agree st' st (k - 1 + 1) n := agree_set st (k - 1) _ _ n (by lia) (by lia)
  have e : st'⟦k - 1⟧ = loA A n b st (k - 1) := idx_iset_self (by lia) (by vjl_arith [L.len])
  have hcur := L.cur hk
  refine ⟨L.ctx, L.n1, by lia, by lia, by rw [hl]; exact L.len, by rw [hl]; exact L.blocks, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [pnorm_congr A n (k - 1) (by lia) ag]
    exact range_sound hG hA st k k1 hk hcur.1 hhi
  · intro j hj
    rw [mem_irange] at hj
    rw [loA_congr A n b j (by lia) (ag.mono (by lia) le_rfl), hiA_congr A n b j (by lia) (ag.mono (by lia) le_rfl),
      ag j (mem_irange.mpr ⟨by lia, hj.2⟩)]
    rcases (show j = k ∨ k + 1 ≤ j by lia) with rfl | h
    · exact ⟨hcur.1, hhi⟩
    · exact L.above j (mem_irange.mpr ⟨h, hj.2⟩)
  · intro _
    rw [loA_congr A n b (k - 1) (by lia) ag, hiA_congr A n b (k - 1) (by lia) ag, e]
    obtain ⟨D, M', X, E⟩ := L.eb hk (by lia) (L.pn hk)
    exact ⟨le_rfl, lo_le_hi A n b st (k - 1) (E.pv' (k - 1) (by lia) (by lia)).1⟩
  · intro v
    rw [foundL_set _ n _ _ L.n1 (by lia) (by lia), L.mem v]
    constructor
    · rintro ⟨hv, h | h⟩
      · lia
      refine ⟨hv, Or.inr ?_⟩
      rw [Bef_split n v st' (k - 1) (by lia), show k - 1 + 1 = k by ring,
        Bef_congr n v k (ag.mono (by lia) le_rfl)]
      exact Or.inl h
    · rintro ⟨hv, h | h⟩
      · lia
      refine ⟨hv, Or.inr ?_⟩
      rw [Bef_split n v st' (k - 1) (by lia), show k - 1 + 1 = k by ring,
        Bef_congr n v k (ag.mono (by lia) le_rfl)] at h
      rcases h with h | ⟨h1, h2⟩
      · exact h
      · have hag : Agree v st (k - 1 + 1) n := by rw [show k - 1 + 1 = k by ring]; exact h1.trans (ag.mono (by lia) le_rfl)
        have := complete_at hG hA hv (k - 1) (by lia) (by lia) hag
        rw [e] at h2
        lia
  · rw [foundL_set _ n _ _ L.n1 (by lia) (by lia)]; exact L.nodup

theorem enum_leaf {G : List (List Int)} {A : List Int} {n b : Int} {st0 st1 : List Int}
    (L : EnumLoop G A n b 1 st0) (hhi : st0⟦1⟧ ≤ hiA A n b st0 1) (hag : Agree st1 st0 1 n)
    (hlen : n ≤ st1.length) (hblocks : ((st1.length : Int) - n) % n = 0)
    (hf : (foundL st1 n = foundL st0 n ∧ ¬ Short G n b (xs st0 n)) ∨
      (foundL st1 n = foundL st0 n ++ [xs st0 n] ∧ Short G n b (xs st0 n))) :
    EnumLoop G A n b 1 st1⟦1 ↦ st1⟦1⟧ + 1⟧ := by
  obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
  have n1 := L.n1
  set st' := st1⟦1 ↦ st1⟦1⟧ + 1⟧
  have hst' : st' = st1⟦(1 : Int) ↦ st1⟦1⟧ + 1⟧ := rfl
  have hl : st'.length = st1.length := List.length_set ..
  have ag1 : Agree st' st1 (1 + 1) n := by rw [hst']; exact agree_set st1 1 _ _ n le_rfl (by lia)
  have ag : Agree st' st0 (1 + 1) n := ag1.trans (hag.mono (by lia) le_rfl)
  have e : st'⟦1⟧ = st0⟦1⟧ + 1 := by
    rw [hst', idx_iset_self le_rfl (by lia), hag 1 (mem_irange.mpr ⟨le_rfl, n1⟩)]
  have hcur := L.cur n1
  have fs : foundL st' n = foundL st1 n := by rw [hst']; exact foundL_set _ n _ _ n1 le_rfl n1
  have hb : ∀ v, Bef n v st' 1 ↔ Bef n v st0 1 ∨ Agree v st0 1 n := by
    intro v
    rw [Bef_split n v st' 1 n1, Bef_congr n v (1 + 1) ag, Bef_split n v st0 1 n1, e, agree_split n1]
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (Or.inl h)
      · rcases (show v⟦1⟧ < st0⟦1⟧ ∨ v⟦1⟧ = st0⟦1⟧ by lia) with h3 | h3
        · exact Or.inl (Or.inr ⟨h1.trans ag, h3⟩)
        · exact Or.inr ⟨h3, h1.trans ag⟩
    · rintro ((h | ⟨h1, h2⟩) | ⟨h1, h2⟩)
      · exact Or.inl h
      · exact Or.inr ⟨h1.trans ag.symm, by lia⟩
      · exact Or.inr ⟨h2.trans ag.symm, by lia⟩
  refine ⟨L.ctx, n1, le_rfl, by lia, by rw [hl]; exact hlen, by rw [hl]; exact hblocks, ?_, ?_, ?_, ?_, ?_⟩
  · intro _
    rw [pnorm_congr A n 1 (by lia) ag]
    exact L.pn n1
  · intro j hj
    rw [mem_irange] at hj
    rw [loA_congr A n b j (by lia) (ag.mono (by lia) le_rfl), hiA_congr A n b j (by lia) (ag.mono (by lia) le_rfl),
      ag j (mem_irange.mpr hj)]
    exact L.above j (mem_irange.mpr hj)
  · intro _
    rw [loA_congr A n b 1 (by lia) ag, hiA_congr A n b 1 (by lia) ag, e]
    exact ⟨by vjl_arith [hcur.1], by vjl_arith⟩
  · intro v
    rw [fs, hb v]
    have key : ∀ w, Short G n b w → (w = xs st0 n ↔ Agree w st0 1 n) := fun w hw => eq_xs (by lia) hw.1
    rcases hf with ⟨hf, hns⟩ | ⟨hf, hs⟩
    · rw [hf, L.mem v]
      constructor
      · rintro ⟨hv, h | h⟩
        · lia
        exact ⟨hv, Or.inr (Or.inl h)⟩
      · rintro ⟨hv, h | h | h⟩
        · lia
        · exact ⟨hv, Or.inr h⟩
        · exact absurd ((key v hv).mpr h ▸ hv) hns
    · rw [hf, List.mem_append, L.mem v, List.mem_singleton]
      constructor
      · rintro (⟨hv, h | h⟩ | h)
        · lia
        · exact ⟨hv, Or.inr (Or.inl h)⟩
        · subst h; exact ⟨hs, Or.inr (Or.inr ((key _ hs).mp rfl))⟩
      · rintro ⟨hv, h | h | h⟩
        · lia
        · exact Or.inl ⟨hv, Or.inr h⟩
        · exact Or.inr ((key v hv).mpr h)
  · rw [fs]
    rcases hf with ⟨hf, -⟩ | ⟨hf, hs⟩
    · rw [hf]; exact L.nodup
    · rw [hf]
      refine List.nodup_append.mpr ⟨L.nodup, List.nodup_singleton _, ?_⟩
      intro a ha c hc
      rw [List.mem_singleton] at hc
      subst hc
      intro h; subst h
      obtain ⟨-, h⟩ := (L.mem _).mp ha
      rcases h with h | h
      · lia
      · exact not_Bef n _ _ 1 ((eq_xs (by lia) hs.1).mp rfl) h

theorem enum_entry {G : List (List Int)} {A : List Int} {n b M : Int} (hG : GramB G n M) (hA : BarOK G n A)
    (b0 : 0 ≤ b) (bM : b ≤ M) (n1 : 1 ≤ n) :
    EnumLoop G A n b n ((List.replicate n.toNat 0)⟦n ↦ loA A n b (List.replicate n.toNat 0) n⟧) := by
  set z := List.replicate n.toNat (0 : Int)
  set st := z⟦n ↦ loA A n b z n⟧
  have hz : (z.length : Int) = n := by simp [z]; lia
  have hl : (st.length : Int) = n := by simp [st]; lia
  have ag : Agree st z (n + 1) n := agree_nil _ _ _ _ (by lia)
  have e : st⟦n⟧ = loA A n b z n := idx_iset_self n1 (by lia)
  have hp : 1 ≤ piv A n n := by rw [piv_eq hA n (by lia) le_rfl]; have := hG.gram.lead_pos n.toNat le_rfl; lia
  refine ⟨⟨M, hG, hA, b0, bM⟩, n1, n1, by lia, by lia, by rw [hl]; simp, ?_, ?_, ?_, ?_, ?_⟩
  · intro _; rw [pnorm_top]; vjl_arith
  · intro j hj; rw [mem_irange] at hj; lia
  · intro _
    rw [loA_congr A n b n (by lia) ag, hiA_congr A n b n (by lia) ag, e]
    exact ⟨le_rfl, lo_le_hi A n b z n hp⟩
  · intro v
    rw [foundL_nil st n hl]
    simp only [List.not_mem_nil, false_iff, not_and]
    intro hv h
    rcases h with h | h
    · lia
    · rw [Bef_split n v st n le_rfl] at h
      rcases h with h | ⟨h1, h2⟩
      · exact Bef_top n v st h
      · have := complete_at hG hA hv n n1 le_rfl h1
        rw [loA_congr A n b n (by lia) ag] at this
        rw [e] at h2
        lia
  · rw [foundL_nil st n hl]; exact List.nodup_nil

theorem muE_leaf (st st' : List Int) (n : Int) (hn : 1 ≤ n) (hag : Agree st' st (1 + 1) n)
    (hv : st'⟦1⟧ = st⟦1⟧ + 1) (hz : st'⟦1⟧ ≤ IntTy.i64.max) : muE st' n 1 < muE st n 1 := by
  rw [muE_eq _ _ _ hn, muE_eq _ _ _ hn, SB_cons st' 1 n hn, SB_cons st 1 n hn, SB_congr _ _ hag]
  have e : (IntTy.i64.max - st'⟦1⟧).toNat + 1 = (IntTy.i64.max - st⟦1⟧).toNat := by lia
  rw [← e]
  have := radix_power_pos (1 : Int).toNat
  grind

theorem leaf_ok {G : List (List Int)} {A : List Int} {n b : Int} {st : List Int} {D M X : Int}
    (E : EB G A n b st 0 D M X) :
    TgOK ((irange 1 n).map fun i => st⟦0 + i⟧) G n ∧
      DotOK (timesG ((irange 1 n).map fun i => st⟦0 + i⟧) G n) ((irange 1 n).map fun i => st⟦0 + i⟧) n := by
  set x := (irange 1 n).map fun i => st⟦0 + i⟧
  have n0 : 0 ≤ n := by vjl_arith [E.n1]
  have M0 : 0 ≤ M := by vjl_arith [E.M1]
  have hx : ∀ j ∈ irange 1 n, |x⟦j⟧| ≤ X := fun j hj => by
    rw [mem_irange] at hj
    rw [idx_map_irange _ hj.1 hj.2, zero_add]; exact E.xj j (by lia) hj.2
  have hnX := E.nX
  have hXM : n * (X * M) ≤ D * D * M := by
    have : n * X * M ≤ D * M * M := mul_le_mul_of_nonneg_right hnX M0
    have : D * M * M ≤ D * D * M := by
      have := mul_le_mul_of_nonneg_left E.MD (mul_nonneg E.D0 M0); vjl_arith
    vjl_arith
  have bounded : Bnd X x n := ⟨by simp [x], hx⟩
  have capacity : D*D*M ≤ IntTy.i64.max := by
    have bound := E.small
    have nonneg : 0 ≤ D*D*M := mul_nonneg (mul_self_nonneg D) M0
    lia
  refine ⟨tgOK_of x G n X M bounded E.gent (hXM.trans capacity),
    dotOK_of _ x n (n*(X*M)) X (bnd_timesG x G n X M bounded E.gent n0) bounded ?_⟩
  rw [show n * (n * (X * M) * X) = n*n*M*(X*X) by ring]
  exact E.nnX.trans capacity

theorem lo_abs {G : List (List Int)} {A : List Int} {n b : Int} {x : List Int} {k D M X : Int}
    (E : EB G A n b x k D M X) (hk1 : 1 ≤ k) : |loA A n b x k| ≤ D * D * M + D * D * M := by
  obtain ⟨-, -, h3, h4⟩ := kv_bounds E hk1
  obtain ⟨r0, rK⟩ := sqrt_le_self _ h3
  have hs := E.lsum_le k hk1 le_rfl E.kn
  have hp := E.pv' k (by lia) E.kn
  unfold loA
  split_ifs with h
  · have := E.M1; have := E.MD; rw [abs_one]; vjl_arith
  · rw [abs_neg]
    refine le_trans (fdiv_abs _ _ hp.1) (le_trans (abs_add_le _ _) ?_)
    unfold Kv
    rw [abs_of_nonneg r0]; vjl_arith

theorem lead_succ_le (g : ℕ → ℕ → ℤ) (N : ℕ) (hg : ∀ a b, a < N → b < N → g a b = g b a)
    (hpos : ∀ m ≤ N, 0 < lead g m) (m : ℕ) (hm : m < N) : lead g (m + 1) ≤ lead g m * g m m := by
  set e : ℕ → ℤ := fun j => if j = m then 1 else 0
  have h := T_le g N e hg hpos m hm.le
  have h1 : T g N e m = lead g (m + 1) := by
    unfold T
    rw [Finset.sum_eq_single m, Finset.sum_eq_single m, lead_succ]
    · simp [e]
    · intro j _ hj; simp [e, hj]
    · intro hj; simp at hj; lia
    · intro i _ hi; simp [e, hi]
    · intro hj; simp at hj; lia
  have h0 : T g N e 0 = g m m := by
    rw [T_zero, Finset.sum_eq_single m, Finset.sum_eq_single m]
    · simp [e]
    · intro j _ hj; simp [e, hj]
    · intro hj; simp at hj; lia
    · intro i _ hi; simp [e, hi]
    · intro hj; simp at hj; lia
  rw [h1, h0] at h; exact h

theorem piv_mono {G : List (List Int)} {A : List Int} {n M : Int} (hG : GramB G n M) (hA : BarOK G n A)
    (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ n) : piv A n k ≤ M * piv A n (k - 1) := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by lia⟩
  have hsym : ∀ a c, a < N → c < N → ent G a c = ent G c a := by simpa using hG.gram.symm
  have hpos : ∀ m ≤ N, 0 < lead (ent G) m := by simpa using hG.gram.lead_pos
  have hb : ∀ a c, a < N → c < N → |ent G a c| ≤ M := by simpa using hG.ent_le
  rw [piv_eq hA k (by lia) h2, piv_eq hA (k - 1) (by lia) (by lia),
    show k.toNat = (k - 1).toNat + 1 by lia]
  have := lead_succ_le (ent G) N hsym hpos (k - 1).toNat (by lia)
  have h3 := hpos (k - 1).toNat (by lia)
  have h4 := le_trans (le_abs_self _) (hb (k - 1).toNat (k - 1).toNat (by lia) (by lia))
  vjl_arith

theorem width_sq {G : List (List Int)} {A : List Int} {n b M : Int} (hG : GramB G n M) (hA : BarOK G n A)
    (b0 : 0 ≤ b) (bM : b ≤ M) (x : List Int) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ n) (hK : ¬ Kv A n b x k < 0)
    (hP : 0 ≤ pnorm A n x k) :
    ((hiA A n b x k - loA A n b x k + 1).toNat : Int) ^ 2 * piv A n k ≤ 9 * M * piv A n (k - 1) := by
  have hmono := piv_mono hG hA k h1 h2
  have M0 : 0 ≤ M := b0.trans bM
  have hp : 0 < piv A n k := by
    rw [piv_eq hA k (by lia) h2]; exact hG.gram.lead_pos k.toNat (by lia)
  have hq : 0 < piv A n (k - 1) := by
    rw [piv_eq hA (k - 1) (by lia) (by lia)]; exact hG.gram.lead_pos _ (by lia)
  unfold hiA loA
  rw [ite_eq_right hK, ite_eq_right hK]
  set K := Kv A n b x k
  set r := Int.sqrt K
  set s := lsum A n x k
  set D := piv A n k
  have K0 : 0 ≤ K := by lia
  obtain ⟨r0, rr, -⟩ := sqrt_facts K K0
  rw [Int.fdiv_eq_ediv_of_nonneg _ hp.le, Int.fdiv_eq_ediv_of_nonneg _ hp.le]
  have e1 := Int.ediv_mul_le (r - s) hp.ne'
  have e2 := Int.ediv_mul_le (r + s) hp.ne'
  set u := (r - s) / D + (r + s) / D
  have hu : u * D ≤ 2 * r := by simp only [u]; vjl_arith [add_mul ((r - s) / D) ((r + s) / D) D]
  have hK' : K ≤ piv A n (k - 1) * b * D := by
    show piv A n (k - 1) * (b * piv A n k - pnorm A n x k) ≤ _
    vjl_arith [mul_nonneg hq.le hP]
  rw [show (r - s) / D - -((r + s) / D) + 1 = u + 1 by simp only [u]; ring]
  rcases (show u + 1 ≤ 0 ∨ 0 ≤ u by lia) with hneg | hpos
  · rw [show (u + 1).toNat = 0 by lia]; simp; grind
  rw [show ((u + 1).toNat : Int) = u + 1 by lia]
  have hu2 : u * u * (D * D) ≤ 4 * (piv A n (k - 1) * b * D) := by
    have : (u * D) * (u * D) ≤ (2 * r) * (2 * r) := by
      have : 0 ≤ u * D := mul_nonneg hpos hp.le
      exact mul_self_le_mul_self this hu
    grind
  have hu3 : u * u * D ≤ 4 * (piv A n (k - 1) * b) := by
    have : (u * u * D) * D ≤ 4 * (piv A n (k - 1) * b) * D := by grind
    exact le_of_mul_le_mul_right this hp
  rcases (show u ≤ 1 ∨ 2 ≤ u by lia) with hs | hs
  · have h4 : (u + 1) ^ 2 ≤ 4 := by
      have := Int.mul_le_mul (show u + 1 ≤ 2 by lia) (show u + 1 ≤ 2 by lia) (by lia) (by norm_num)
      vjl_arith [this]
    vjl_arith [mul_le_mul_of_nonneg_right h4 hp.le, hmono, mul_nonneg M0 hq.le]
  · have h4 : 4 * (u + 1) ^ 2 ≤ 9 * (u * u) := by
      vjl_arith [mul_nonneg (show (0 : ℤ) ≤ u - 2 by lia) (show (0 : ℤ) ≤ 5 * u + 2 by lia)]
    have hbq : piv A n (k - 1) * b ≤ piv A n (k - 1) * M := mul_le_mul_of_nonneg_left bM hq.le
    vjl_arith [mul_le_mul_of_nonneg_right h4 hp.le, hu3, hbq]

theorem pnorm_nonneg {G : List (List Int)} {A : List Int} {n M : Int} (hG : GramB G n M) (hA : BarOK G n A)
    (x : List Int) (k : Int) (h0 : 0 ≤ k) (h1 : k ≤ n) : 0 ≤ pnorm A n x k := by
  rw [pnorm_eq hG hA x k h0 h1]
  exact T_nonneg _ _ _ hG.gram.symm hG.gram.lead_pos _ (by lia)

theorem sum_sq_le (l : List Int) (a : Int → Int) (p R : Int) (hp : 0 ≤ p)
    (ha : ∀ t ∈ l, a t ^ 2 * p ≤ R) :
    (l.map a).sum ^ 2 * p ≤ (l.length : Int) ^ 2 * R := by
  let term (i : Fin l.length) := a l[i]
  have cauchy := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun _ : Fin l.length => (1 : Int)) term
  simp only [one_mul, one_pow, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one] at cauchy
  have bounded : (∑ i, term i ^ 2) * p ≤ (l.length : Int) * R := by
    rw [Finset.sum_mul]
    simpa [term] using Finset.sum_le_sum (s := Finset.univ) (g := fun _ : Fin l.length => R)
      fun i _ => ha _ (List.getElem_mem i.isLt)
  rw [← List.ofFn_getElem_eq_map l a, List.sum_ofFn]
  change (∑ i, term i) ^ 2 * p ≤ _
  calc _ ≤ (l.length : Int) * (∑ i, term i ^ 2) * p := mul_le_mul_of_nonneg_right cauchy hp
       _ = l.length * ((∑ i, term i ^ 2) * p) := mul_assoc ..
       _ ≤ _ := by simpa [pow_two, mul_assoc] using mul_le_mul_of_nonneg_left bounded (Int.natCast_nonneg l.length)

open Classical in
theorem partition_len (L : List (List Int)) (K lo hi : Int) (h : ∀ v ∈ L, lo ≤ v⟦K⟧ ∧ v⟦K⟧ ≤ hi) :
    (L.length : Int) ≤ ((irange lo hi).map fun t => ((L.filter fun v => v⟦K⟧ = t).length : Int)).sum := by
  induction L with
  | nil => simp
  | cons v L ih =>
    have h1 := ih fun w hw => h w (List.mem_cons_of_mem _ hw)
    have hv := h v (List.mem_cons_self ..)
    have e : ((irange lo hi).map fun t => (((v :: L).filter fun v => v⟦K⟧ = t).length : Int)).sum =
        ((irange lo hi).map fun t => ((L.filter fun v => v⟦K⟧ = t).length : Int)).sum +
          ((irange lo hi).map fun t => if v⟦K⟧ = t then (1 : Int) else 0).sum := by
      rw [← List.sum_map_add]
      congr 1
      refine List.map_congr_left fun t _ => ?_
      rw [List.filter_cons]
      split_ifs with h' <;> simp_all
    rw [e, List.length_cons]
    have : (1 : Int) ≤ ((irange lo hi).map fun t => if v⟦K⟧ = t then (1 : Int) else 0).sum := by
      have hm : (1 : Int) ∈ (irange lo hi).map fun t => if v⟦K⟧ = t then (1 : Int) else 0 :=
        List.mem_map.mpr ⟨v⟦K⟧, mem_irange.mpr hv, by simp⟩
      exact List.single_le_sum (fun y hy => by
        obtain ⟨t, -, rfl⟩ := List.mem_map.mp hy; split_ifs <;> lia) _ hm
    push_cast; vjl_arith

open Classical in
theorem count_bound {G : List (List Int)} {A : List Int} {n b M : Int} (hG : GramB G n M) (hA : BarOK G n A)
    (b0 : 0 ≤ b) (bM : b ≤ M) : ∀ k : ℕ, (k : Int) ≤ n → ∀ (x : List Int) (L : List (List Int)),
    n ≤ x.length → L.Nodup → (∀ v ∈ L, Short G n b v ∧ Agree v x (k + 1) n) →
    (L.length : Int) ^ 2 * piv A n k ≤ (9 * M) ^ k := by
  intro k
  induction k with
  | zero =>
    intro _ x L _ hnd hL
    have hall : ∀ v ∈ L, v = xs x n := fun v hv =>
      (eq_xs (by vjl_arith [hG.nonneg]) (hL v hv).1.1).mpr (by simpa using (hL v hv).2)
    have : L.length ≤ 1 := by
      match L, hnd, hall with
      | [], _, _ => simp
      | [_], _, _ => simp
      | a :: c :: t, hnd, hall =>
        have hac : a = c := (hall a (by simp)).trans (hall c (by simp)).symm
        exact absurd (by rw [hac]; exact List.mem_cons_self) (List.nodup_cons.mp hnd).1
    simp only [Nat.cast_zero, pow_zero]
    rw [show piv A n 0 = 1 by simp [piv]]
    have : (L.length : Int) ≤ 1 := by exact_mod_cast this
    vjl_arith
  | succ k ih =>
    intro hk x L hx hnd hL
    set K : Int := ((k + 1 : ℕ) : Int)
    have hK1 : 1 ≤ K := by simp [K]
    by_cases hne : L = []
    · subst hne; simp; have := hG.one; vjl_arith
    obtain ⟨v0, hv0⟩ := List.exists_mem_of_ne_nil L hne
    have hKv : ¬ Kv A n b x K < 0 := by
      have := (range_complete hG hA v0 (hL v0 hv0).1 K hK1 hk).1
      rwa [Kv_congr A n b K (by vjl_lia) (hL v0 hv0).2] at this
    have hrange : ∀ v ∈ L, loA A n b x K ≤ v⟦K⟧ ∧ v⟦K⟧ ≤ hiA A n b x K := fun v hv =>
      complete_at hG hA (hL v hv).1 K hK1 hk (hL v hv).2
    have hpart := partition_len L K _ _ hrange
    have hp : 0 < piv A n k := by
      rw [piv_eq hA k (by vjl_lia) (by vjl_lia)]; exact hG.gram.lead_pos _ (by vjl_lia)
    have hR : (0 : Int) ≤ (9 * M) ^ k := by have := hG.one; vjl_arith
    have hsub : ∀ t ∈ irange (loA A n b x K) (hiA A n b x K),
        ((L.filter fun v => v⟦K⟧ = t).length : Int) ^ 2 * piv A n k ≤ (9 * M) ^ k := by
      intro t _
      have := ih (by vjl_lia) x⟦K ↦ t⟧ (L.filter fun v => v⟦K⟧ = t)
        (by rw [List.length_set]; exact hx) (hnd.filter _) ?_
      · simpa using this
      intro v hv
      rw [List.mem_filter] at hv
      obtain ⟨hvL, hvt⟩ := hv
      refine ⟨(hL v hvL).1, ?_⟩
      have hvt' : v⟦K⟧ = t := by simpa using hvt
      have ag := (hL v hvL).2
      rw [show ((k : Int) + 1) = K by simp [K]]
      refine (agree_split hk).mpr ⟨?_, ?_⟩
      · rw [hvt', idx_iset_self hK1 (by vjl_lia)]
      · exact ag.trans (agree_set x K t _ n hK1 (by vjl_lia)).symm
    have hsq := sum_sq_le _ _ _ _ hp.le hsub
    rw [length_irange] at hsq
    have hS0 : 0 ≤ (L.length : Int) := by vjl_arith
    have h1 : (L.length : Int) ^ 2 * piv A n k ≤
        ((hiA A n b x K - loA A n b x K + 1).toNat : Int) ^ 2 * (9 * M) ^ k := by
      have := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hS0 hpart 2) hp.le
      vjl_arith
    have hw := width_sq hG hA b0 bM x K hK1 hk hKv (pnorm_nonneg hG hA x K (by vjl_lia) hk)
    rw [show K - 1 = (k : Int) by simp [K]] at hw
    have hpK : 0 < piv A n K := by
      rw [piv_eq hA K (by vjl_lia) hk]; exact hG.gram.lead_pos _ (by vjl_lia)
    have h2 := mul_le_mul_of_nonneg_right h1 hpK.le
    have h3 := mul_le_mul_of_nonneg_right hw hR
    have h4 : (L.length : Int) ^ 2 * piv A n K * piv A n k ≤ 9 * M * (9 * M) ^ k * piv A n k := by grind
    have := le_of_mul_le_mul_right h4 hp
    rw [show (9 * M) ^ (k + 1) = 9 * M * (9 * M) ^ k by ring]; exact this

theorem leaf_eb {G : List (List Int)} {A : List Int} {n b : Int} {st : List Int}
    (L : EnumLoop G A n b 1 st) (hhi : st⟦1⟧ ≤ hiA A n b st 1) : ∃ D M X, EB G A n b st 0 D M X := by
  obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
  have := range_sound hG hA st 1 le_rfl L.n1 (L.cur L.n1).1 hhi
  exact ⟨_, _, _, eb_of hG hA b0 bM L.n1 le_rfl (by vjl_arith [L.n1]) L.len this⟩

theorem short_list_length {G : List (List Int)} {A st : List Int} {n b M : Int}
    (hG : GramB G n M) (hA : BarOK G n A) (b0 : 0 ≤ b) (bM : b ≤ M) (n1 : 1 ≤ n)
    (hlen : n ≤ st.length) (vs : List (List Int)) (distinct : vs.Nodup) (short : ∀ v ∈ vs, Short G n b v) :
    (vs.length : Int) ≤ shortVectorLimit := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by lia⟩
  have hc := count_bound hG hA b0 bM N le_rfl st vs hlen distinct
    (fun v hv => ⟨short v hv, agree_nil _ _ _ _ (by lia)⟩)
  have hpn : 1 ≤ piv A N N := by
    rw [piv_eq hA _ (by lia) le_rfl]
    have := hG.gram.lead_pos N (by simp)
    simp only [Int.toNat_natCast] at this ⊢
    lia
  have dimension : N ≤ 12 := by exact_mod_cast hG.dimension_le
  have power : M ^ N ≤ 2^31 := by simpa using hG.power_le
  have h9 : (9 * M) ^ N ≤ 9 ^ 12 * M ^ N := by
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num) dimension) (pow_nonneg (zero_le_one.trans hG.one) _)
  have square : (vs.length : Int)^2 ≤ 9^12 * 2^31 := by vjl_arith
  exact (sq_le_sq₀ (by positivity) (by decide : 0 ≤ shortVectorLimit)).mp (square.trans (by decide))

theorem EnumLoop.row_count {G : List (List Int)} {A st : List Int} {n b k : Int}
    (L : EnumLoop G A n b k st) : ((st.length : Int) - n) / n ≤ shortVectorLimit := by
  obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
  have count := short_list_length hG hA b0 bM L.n1 L.len (foundL st n) L.nodup
    (fun v hv => ((L.mem v).mp hv).1)
  have nonneg := Int.ediv_nonneg (sub_nonneg.mpr L.len) (show 0 ≤ n by have := L.n1; lia)
  rwa [foundL, length_map_irange _ nonneg] at count

theorem EnumLoop.next_block_fits {G : List (List Int)} {A st : List Int} {n b k : Int}
    (L : EnumLoop G A n b k st) : (st.length : Int) + n ≤ 12 * (shortVectorLimit + 2) := by
  obtain ⟨M, hG, -⟩ := L.ctx
  obtain ⟨rows, blocks⟩ := Int.dvd_of_emod_eq_zero L.blocks
  have dimension := hG.dimension_le
  have positive := L.n1
  have count := L.row_count
  rw [blocks, Int.mul_ediv_cancel_left _ (by lia)] at count
  have nonneg : 0 ≤ rows := by vjl_arith [L.len]
  have bounded := mul_le_mul dimension count nonneg (by decide)
  lia

theorem push_entry {G : List (List Int)} {A : List Int} {n b : Int} {st : List Int}
    (L : EnumLoop G A n b 1 st) (hhi : st⟦1⟧ ≤ hiA A n b st 1) (hs : Short G n b ((irange 1 n).map fun t => st⟦t⟧)) :
    EnumPush G A n b 0 st := by
  have ht : st.take (((st.length : Int) - 0).toNat) = st := List.take_of_length_le (by lia)
  refine ⟨by rw [ht]; exact L, hs, by rw [ht]; exact hhi, by simpa using L.next_block_fits, le_rfl, by vjl_arith [L.n1],
    by simpa using L.len, fun t ht => by rw [mem_irange] at ht; lia⟩

theorem push_step {G : List (List Int)} {A : List Int} {n b i : Int} {st : List Int}
    (P : EnumPush G A n b i st) (hi : i < n) : EnumPush G A n b (i + 1) (st ++ [st⟦i + 1⟧]) := by
  have hl : ((st ++ [st⟦i + 1⟧]).length : Int) = st.length + 1 := by simp
  have hlo := P.lo
  have ht : (st ++ [st⟦i + 1⟧]).take (((st ++ [st⟦i + 1⟧]).length : Int) - (i + 1)).toNat =
      st.take ((st.length : Int) - i).toNat := by
    rw [hl, show (st.length : Int) + 1 - (i + 1) = st.length - i by ring, List.take_append_of_le_length (by lia)]
  have hidx : ∀ t : Int, 1 ≤ t → t ≤ st.length → (st ++ [st⟦i + 1⟧])⟦t⟧ = st⟦t⟧ := fun t h1 h2 =>
    idx_append_left _ _ _ h1 h2
  have hlen := P.len
  refine ⟨by rw [ht]; exact P.base, ?_, by rw [ht]; exact P.top, by rw [hl]; vjl_arith [P.room], by vjl_arith [P.lo],
    by lia, by rw [hl]; lia, ?_⟩
  · have : ((irange 1 n).map fun t => (st ++ [st⟦i + 1⟧])⟦t⟧) = (irange 1 n).map fun t => st⟦t⟧ :=
      List.map_congr_left fun t ht => by rw [mem_irange] at ht; exact hidx t ht.1 (by lia)
    rw [this]; exact P.short
  · intro t ht
    rw [mem_irange] at ht
    rw [hl, hidx t ht.1 (by lia)]
    rcases (show t ≤ i ∨ t = i + 1 by lia) with h | rfl
    · rw [show (st.length : Int) + 1 - (i + 1) + t = st.length - i + t by ring, hidx _ (by lia) (by lia)]
      exact P.pushed t (mem_irange.mpr ⟨ht.1, h⟩)
    · rw [show (st.length : Int) + 1 - (i + 1) + (i + 1) = st.length + 1 by ring, idx_append_right _ _ _ (by lia)]
      simp [idx]

theorem push_exit {G : List (List Int)} {A : List Int} {n b i : Int} {st : List Int}
    (P : EnumPush G A n b i st) (hi : ¬ i < n) : EnumLoop G A n b 1 st⟦1 ↦ st⟦1⟧ + 1⟧ := by
  have hin : i = n := by have := P.hi; lia
  subst hin
  have L := P.base
  have hlo := P.lo
  have hlen := P.len
  set st0 := st.take ((st.length : Int) - i).toNat
  have hl0 : (st0.length : Int) = st.length - i := by simp [st0]; have := P.len; lia
  have hag : Agree st st0 1 st0.length := fun t ht => by
    rw [mem_irange] at ht
    simp only [st0, idx, List.getD_eq_getElem?_getD, List.getElem?_take]
    rw [ite_eq_left (by lia)]
  have hxs : xs st0 i = (irange 1 i).map fun t => st⟦t⟧ :=
    List.map_congr_left fun t ht => by rw [mem_irange] at ht; exact (hag t (mem_irange.mpr ⟨ht.1, by vjl_arith [L.len]⟩)).symm
  have hfp := foundL_push st0 st i L.n1 L.len L.blocks (by lia) hag (fun t ht => by
    rw [show (st0.length : Int) + t = st.length - i + t by lia, P.pushed t ht]
    exact hag t (mem_irange.mpr ⟨(mem_irange.mp ht).1, by vjl_arith [(mem_irange.mp ht).2, L.len]⟩))
  obtain ⟨c, hc⟩ := Int.dvd_of_emod_eq_zero L.blocks
  refine enum_leaf L P.top (hag.mono le_rfl (by vjl_arith [L.len])) (by vjl_arith [L.len])
    (by rw [show (st.length : Int) - i = i * (c + 1) by vjl_arith]; exact Int.mul_emod_right _ _) (Or.inr ⟨hfp, ?_⟩)
  rw [hxs]; exact P.short

theorem coord_i64 {G : List (List Int)} {A : List Int} {n b : Int} {x : List Int} {k D M X : Int}
    (E : EB G A n b x k D M X) (j : Int) (h1 : k + 1 ≤ j) (h2 : j ≤ n) : I64 (x⟦j⟧ + 1) := by
  have := E.xj j h1 h2
  have := E.XDM
  have := E.DDM
  have := E.small
  have := abs_le.mp ‹|x⟦j⟧| ≤ X›
  show IntTy.i64.InRange _
  rw [inRange_i64]; constructor <;> grind

theorem pop_facts (st : List Int) (n k : Int) (hk1 : 1 ≤ k) (hlen : k + 1 ≤ st.length) :
    Agree st⟦k ↦ 0⟧⟦k + 1 ↦ st⟦k ↦ 0⟧⟦k + 1⟧ + 1⟧ st (k + 1 + 1) n ∧
    st⟦k ↦ 0⟧⟦k + 1 ↦ st⟦k ↦ 0⟧⟦k + 1⟧ + 1⟧⟦k + 1⟧ = st⟦k + 1⟧ + 1 := by
  have e1 : st⟦k ↦ 0⟧⟦k + 1⟧ = st⟦k + 1⟧ := idx_iset_ne hk1 (by lia) (by lia)
  refine ⟨(agree_set _ (k + 1) _ (k + 1 + 1) n (by lia) (by lia)).trans (agree_set st k 0 (k + 1 + 1) n hk1 (by lia)), ?_⟩
  rw [idx_iset_self (by lia) (by rw [List.length_set]; exact hlen), e1]

theorem muE_congr {x y : List Int} (n k : Int) (h : Agree x y k n) : muE x n k = muE y n k := by
  unfold muE; split_ifs
  · rfl
  · have := SB_congr k n h; unfold SB at this; rw [this]

theorem rows_of_gram {G : List (List Int)} {n M : Int} (hG : GramB G n M) : Rows G n n := by
  obtain ⟨h1, h2⟩ := hG.gram.sq
  refine ⟨by lia, fun i hi => ?_⟩
  obtain ⟨a, rfl, ha⟩ := nat_of_mem hi
  have := h2 a (by lia); lia

theorem n_small {G : List (List Int)} {n : Int} {A : List Int} (hA : BarOK G n A)
    (hl : IntTy.i64.InRange (A.length : Int)) : n ≤ 3037000500 := by
  rw [inRange_i64, hA.1] at hl; vjl_arith

theorem piv_pos {G : List (List Int)} {A : List Int} {n M : Int} (hG : GramB G n M) (hA : BarOK G n A)
    (k : Int) (h0 : 0 ≤ k) (h1 : k ≤ n) : 1 ≤ piv A n k := by
  rw [piv_eq hA k h0 h1]; have := hG.gram.lead_pos k.toNat (by lia); lia




theorem _root_.IsometryBacktrack.enumerate_short.proof : IsometryBacktrack.enumerate_short.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  case «enumerate_short.entry.pre.zero_vector.2» =>
    obtain ⟨M, hG, -⟩ := pre₁
    exact hG.dimension_le
  case «enumerate_short.loop1.pre.rows_of.4» | «enumerate_short.loop1.pre.slice_vector.4» |
      «enumerate_short.loop1.pre.times_gram.5» =>
    enum_L
    obtain ⟨M, hG, -⟩ := L.ctx
    exact hG.dimension_le
  case «enumerate_short.loop1.pre.rows_of.5» => enum_L; exact L.row_count
  case «enumerate_short.entry.pre.level_range» =>
    subst_vars
    obtain ⟨M, hG, b0, bM⟩ := pre₁
    have := piv_pos hG pre₃ n (by vjl_lia) le_rfl
    exact ⟨G, M, hG, pre₃, b0, bM, by simp only [List.length_replicate]; vjl_lia, pre₂, le_rfl,
      by rw [pnorm_top]; vjl_arith⟩
  case «enumerate_short.entry.bounds.res[n]» => subst_vars; exact ⟨pre₂, by simp only [List.length_replicate]; vjl_lia⟩
  case «enumerate_short.entry.inv.loop1.ctx» => enum_E; exact L.ctx
  case «enumerate_short.entry.inv.loop1.blocks» => enum_E; exact L.blocks
  case «enumerate_short.entry.inv.loop1.pn» => enum_E; exact L.pn
  case «enumerate_short.entry.inv.loop1.cur» => enum_E; exact L.cur
  case «enumerate_short.entry.inv.loop1.mem» => enum_E; exact L.mem
  case «enumerate_short.entry.inv.loop1.nodup» => enum_E; exact L.nodup
  case «enumerate_short.loop1.pre.level_range» =>
    enum_L
    obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
    exact ⟨G, M, hG, hA, b0, bM, L.len, L.klo, ‹k ≤ n›, L.pn ‹_›⟩
  case «enumerate_short.loop1.overflow.add(k)» =>
    have := n_small pre₃ A_len
    show IntTy.i64.InRange _; rw [inRange_i64]; vjl_lia
  case «enumerate_short.loop1.overflow.add(st,k)» =>
    enum_L
    obtain ⟨D, M, X, E⟩ := L.eb ‹k ≤ n› (by vjl_lia) (L.pn ‹_›)
    rw [idx_iset_ne klo (by vjl_lia) (by vjl_lia)]
    exact coord_i64 E (k + 1) le_rfl ‹_›
  case «enumerate_short.loop1.inv.loop1.pn» => enum_L; exact (enum_pop L ‹_› ‹_›).pn
  case «enumerate_short.loop1.inv.loop1.above» => enum_L; exact (enum_pop L ‹_› ‹_›).above
  case «enumerate_short.loop1.inv.loop1.cur» => enum_L; exact (enum_pop L ‹_› ‹_›).cur
  case «enumerate_short.loop1.inv.loop1.mem» => enum_L; exact (enum_pop L ‹_› ‹_›).mem
  case «enumerate_short.loop1.inv.loop1.nodup» => enum_L; exact (enum_pop L ‹_› ‹_›).nodup
  case «enumerate_short.loop1.measure.loop1» =>
    enum_L
    obtain ⟨ag, e⟩ := pop_facts st n k klo (by vjl_lia)
    obtain ⟨D, M, X, E⟩ := L.eb ‹k ≤ n› (by vjl_lia) (L.pn ‹_›)
    have hz := coord_i64 E (k + 1) le_rfl ‹_›
    rw [i64_iff] at hz
    exact Measure.lt_of_lt_after [0] (muE_up st _ n k (by vjl_lia) ‹_› ag e (by vjl_lia))
  case «enumerate_short.loop1.inv.loop1.2.mem» => enum_L; exact (enum_top L ‹_› ‹_› ‹_›).mem
  case «enumerate_short.loop1.inv.loop1.2.nodup» => enum_L; exact (enum_top L ‹_› ‹_› ‹_›).nodup
  case «enumerate_short.loop1.measure.loop1.2» =>
    enum_L
    obtain rfl : k = n := by vjl_lia
    exact Measure.lt_of_lt_after [0] (muE_top st _ k)
  case «enumerate_short.loop1.pre.times_gram.2» => subst_vars; rw [length_map_irange _ (by vjl_lia)]
  case «enumerate_short.loop1.pre.times_gram.3» =>
    enum_L; obtain ⟨M, hG, -⟩ := L.ctx; exact rows_of_gram hG
  case «enumerate_short.loop1.pre.times_gram.4» =>
    enum_L; obtain ⟨D, M, X, E⟩ := leaf_eb L (by vjl_lia); exact (leaf_ok E).1
  case «enumerate_short.loop1.pre.dot.2» => subst_vars; rw [timesG, length_map_irange _ (by vjl_lia)]
  case «enumerate_short.loop1.pre.dot.3» => subst_vars; rw [length_map_irange _ (by vjl_lia)]
  case «enumerate_short.loop1.pre.dot.4» =>
    enum_L; obtain ⟨D, M, X, E⟩ := leaf_eb L (by vjl_lia); exact (leaf_ok E).2
  case «enumerate_short.loop1.inv.loop2.2» =>
    enum_L
    refine push_entry L (by vjl_lia) ⟨by rw [length_map_irange _ (by vjl_lia)], ?_, ?_⟩
    · have := ‹0 < dotL _ _ n›; simpa [formL] using this
    · have := ‹dotL _ _ n ≤ b›; simpa [formL] using this
  case «enumerate_short.loop1.measure.loop2» => subst_vars; exact meas3 _ _
  case «enumerate_short.loop1.overflow.add(st)» | «enumerate_short.loop1.overflow.add(st).2» =>
    enum_L; obtain ⟨D, M, X, E⟩ := leaf_eb L (by vjl_lia); exact coord_i64 E 1 le_rfl n1
  case «enumerate_short.loop1.inv.loop1.3.pn» | «enumerate_short.loop1.inv.loop1.3.above» | «enumerate_short.loop1.inv.loop1.3.cur» | «enumerate_short.loop1.inv.loop1.3.mem» |
      «enumerate_short.loop1.inv.loop1.3.nodup» | «enumerate_short.loop1.inv.loop1.4.pn» | «enumerate_short.loop1.inv.loop1.4.above» | «enumerate_short.loop1.inv.loop1.4.cur» |
      «enumerate_short.loop1.inv.loop1.4.mem» | «enumerate_short.loop1.inv.loop1.4.nodup» =>
    enum_L
    have hns : ¬ Short G n b (xs st n) := fun h => by
      have h1 := h.2.1; have h2 := h.2.2
      simp only [formL, xs] at h1 h2
      simp only [zero_add] at *
      exact absurd h1 (by vjl_lia)
    have L' := enum_leaf L (by vjl_lia) (fun t _ => rfl) L.len L.blocks (Or.inl ⟨rfl, hns⟩)
    first | exact L'.pn | exact L'.above | exact L'.cur | exact L'.mem | exact L'.nodup
  case «enumerate_short.loop1.measure.loop1.3» | «enumerate_short.loop1.measure.loop1.4» =>
    enum_L
    obtain ⟨D, M, X, E⟩ := leaf_eb L (by vjl_lia)
    have hz := coord_i64 E 1 le_rfl n1
    rw [i64_iff] at hz
    have ag : Agree st⟦1 ↦ st⟦1⟧ + 1⟧ st (1 + 1) n := agree_set st 1 _ _ n le_rfl (by vjl_lia)
    have e : st⟦1 ↦ st⟦1⟧ + 1⟧⟦1⟧ = st⟦1⟧ + 1 := idx_iset_self le_rfl (by vjl_lia)
    exact Measure.lt_of_lt_after [0] (muE_leaf st _ n n1 ag e (by vjl_lia))
  case «enumerate_short.loop1.pre.level_range.2» =>
    enum_L
    obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
    exact ⟨G, M, hG, hA, b0, bM, L.len, by vjl_lia, by vjl_lia, range_sound hG hA st k klo ‹_› (L.cur ‹_›).1 (by vjl_lia)⟩
  case «enumerate_short.loop1.inv.loop1.5.pn» => enum_L; exact (enum_down L ‹_› ‹_› (by vjl_lia)).pn
  case «enumerate_short.loop1.inv.loop1.5.above» => enum_L; exact (enum_down L ‹_› ‹_› (by vjl_lia)).above
  case «enumerate_short.loop1.inv.loop1.5.cur» => enum_L; exact (enum_down L ‹_› ‹_› (by vjl_lia)).cur
  case «enumerate_short.loop1.inv.loop1.5.mem» => enum_L; exact (enum_down L ‹_› ‹_› (by vjl_lia)).mem
  case «enumerate_short.loop1.inv.loop1.5.nodup» => enum_L; exact (enum_down L ‹_› ‹_› (by vjl_lia)).nodup
  case «enumerate_short.loop1.measure.loop1.5» =>
    enum_L
    obtain ⟨M, hG, hA, b0, bM⟩ := L.ctx
    have hpn := range_sound hG hA st k klo ‹_› (L.cur ‹_›).1 (by vjl_lia)
    obtain ⟨D, M', X, E⟩ := L.eb ‹_› (by vjl_lia) (L.pn ‹_›)
    have E' := eb_of hG hA b0 bM n1 (show 0 ≤ k - 1 by vjl_lia) (by vjl_lia) L.len hpn
    have hlo := lo_abs E' (by vjl_lia)
    have hsm := E'.small
    have ag : Agree st⟦k - 1 ↦ loA A n b st (k - 1)⟧ st k n := by
      have := agree_set st (k - 1) (loA A n b st (k - 1)) (k - 1 + 1) n (by vjl_lia) (by vjl_lia)
      rwa [show k - 1 + 1 = k by ring] at this
    have e : st⟦k - 1 ↦ loA A n b st (k - 1)⟧⟦k - 1⟧ = loA A n b st (k - 1) :=
      idx_iset_self (by vjl_lia) (by vjl_lia)
    refine Measure.lt_of_lt_after [0] (muE_down st _ n k (by vjl_lia) ‹_› ag ?_)
    rw [e]; have := abs_le.mp hlo; vjl_arith
  case «enumerate_short.loop1.post(res).1» =>
    enum_L
    refine ⟨fun v => (L.mem v).trans ⟨fun h => h.1, fun h => ⟨h, Or.inl (by vjl_lia)⟩⟩, L.nodup⟩
  case «enumerate_short.loop1.post(res).2» =>
    enum_L
    rw [foundL, length_map_irange _ (Int.ediv_nonneg (by vjl_lia) (by vjl_lia))]
    exact L.row_count
  case «enumerate_short.loop2.inv.loop2.2» => enum_P; exact push_step P ‹_›
  case «enumerate_short.loop2.measure.loop2» =>
    enum_P
    have hl := P.len
    have hm : muE (st ++ [st⟦i + 1⟧]) n 1 = muE st n 1 :=
      muE_congr n 1 fun t ht => by rw [mem_irange] at ht; exact idx_append_left _ _ _ ht.1 (by vjl_lia)
    rw [hm]
    exact Measure.lt_of_lt_after [0, _] (by vjl_lia)
  case «enumerate_short.loop2.overflow(st)» =>
    have fits : (st.length : Int) ≤ 12 * (shortVectorLimit + 2) := by vjl_lia
    exact fits.trans_lt (by decide)
  case «enumerate_short.loop2.overflow.add(st)» =>
    enum_P
    have L := P.base
    obtain ⟨D, M, X, E⟩ := leaf_eb L P.top
    have := coord_i64 E 1 le_rfl n1
    have hl := P.len
    have h1 : (st.take ((st.length : Int) - i).toNat)⟦1⟧ = st⟦1⟧ := by
      simp only [idx, List.getD_eq_getElem?_getD, List.getElem?_take]; rw [ite_eq_left (by vjl_lia)]
    rwa [h1] at this
  case «enumerate_short.loop2.inv.loop1.blocks» => enum_P; exact (push_exit P ‹_›).blocks
  case «enumerate_short.loop2.inv.loop1.pn» => enum_P; exact (push_exit P ‹_›).pn
  case «enumerate_short.loop2.inv.loop1.above» => enum_P; exact (push_exit P ‹_›).above
  case «enumerate_short.loop2.inv.loop1.cur» => enum_P; exact (push_exit P ‹_›).cur
  case «enumerate_short.loop2.inv.loop1.mem» => enum_P; exact (push_exit P ‹_›).mem
  case «enumerate_short.loop2.inv.loop1.nodup» => enum_P; exact (push_exit P ‹_›).nodup
  case «enumerate_short.loop2.measure.loop1» =>
    enum_P
    have L := P.base
    obtain ⟨D, M, X, E⟩ := leaf_eb L P.top
    have hz := coord_i64 E 1 le_rfl n1
    have hl := P.len
    have h1 : (st.take ((st.length : Int) - i).toNat)⟦1⟧ = st⟦1⟧ := by
      simp only [idx, List.getD_eq_getElem?_getD, List.getElem?_take]; rw [ite_eq_left (by vjl_lia)]
    rw [h1, i64_iff] at hz
    have ag : Agree st⟦1 ↦ st⟦1⟧ + 1⟧ st (1 + 1) n := agree_set st 1 _ _ n le_rfl (by vjl_lia)
    have e : st⟦1 ↦ st⟦1⟧ + 1⟧⟦1⟧ = st⟦1⟧ + 1 := idx_iset_self le_rfl (by vjl_lia)
    exact Measure.lt_of_lt_after [0] (muE_leaf st _ n n1 ag e (by vjl_lia))
  all_goals vjl_close2

theorem _root_.IsometryBacktrack.short_vectors.proof : IsometryBacktrack.short_vectors.Obligations := by
  vjl_auto2
  case «short_vectors.entry.pre.bareiss» =>
    obtain ⟨M, h, -⟩ := pre₁; exact ⟨M, h⟩

end IsometryBacktrack
