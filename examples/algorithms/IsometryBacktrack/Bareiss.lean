/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import IsometryBacktrack.Invariants

set_option autoImplicit false

open Vjl Vjl.Logic
namespace IsometryBacktrack.PB
open IsoMath

theorem gb_nn {G : List (List Int)} {n M : Int} (h : GramB G n M) : n * n ≤ IntTy.i64.max / 2 := by
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, n = N := ⟨n.toNat, by have := h.nonneg; lia⟩
  have hs := h.small
  simp only [Int.toNat_natCast] at hs
  have h1 : (N : Int) ≤ N.factorial := by exact_mod_cast Nat.self_le_factorial N
  have h2 : (1 : Int) ≤ M ^ (2 * N + 1) := one_le_pow₀ h.one
  have h3 : (0 : Int) ≤ N := by vjl_arith
  have h4 : (N.factorial : Int) ^ 2 ≤ (N.factorial : Int) ^ 2 * M ^ (2 * N + 1) :=
    le_mul_of_one_le_right (by vjl_arith) h2
  vjl_arith

theorem gb_rows {G : List (List Int)} {n M : Int} (h : GramB G n M) :
    (G.length : Int) = n ∧ ∀ a ∈ irange 1 n, ((G⟦a⟧).length : Int) = n := by
  obtain ⟨h1, h2⟩ := h.gram.sq
  have h0 := h.nonneg
  refine ⟨by lia, fun a ha => ?_⟩
  rw [mem_irange] at ha
  have := h2 (a - 1).toNat (by lia)
  rw [show (((a - 1).toNat : ℕ) : Int) + 1 = a by lia] at this
  lia

theorem gb_D {G : List (List Int)} {n M : Int} (h : GramB G n M) :
    2 * ((n.toNat.factorial : Int) * M ^ n.toNat) * ((n.toNat.factorial : Int) * M ^ n.toNat) ≤
      IntTy.i64.max := by
  have hs := h.small
  have hM : (1 : Int) ≤ M := h.one
  have e : M ^ (2 * n.toNat + 1) = M ^ n.toNat * M ^ n.toNat * M := by ring
  have hp : (0 : Int) ≤ M ^ n.toNat * M ^ n.toNat := by vjl_arith
  have : M ^ n.toNat * M ^ n.toNat ≤ M ^ (2 * n.toNat + 1) := by
    rw [e]; exact le_mul_of_one_le_right hp hM
  have hf : (0 : Int) ≤ (n.toNat.factorial : Int) ^ 2 := by vjl_arith
  vjl_arith

theorem bz_abs {G : List (List Int)} {n M : Int} (h : GramB G n M) (m : ℕ) (a c : Int)
    (hm : m < n.toNat) (ha2 : a ≤ n) (hc2 : c ≤ n) :
    |bz G m a c| ≤ (n.toNat.factorial : Int) * M ^ n.toNat :=
  (bord_abs_le (ent G) n.toNat M (fun a b ha hb => h.ent_le a b ha hb) m (a - 1).toNat (c - 1).toNat hm
    (by lia) (by lia)).trans (fact_mono M h.one (m + 1) n.toNat (by lia))

theorem lead_bz (G : List (List Int)) (k : Int) (hk : 1 ≤ k) :
    lead (ent G) k.toNat = bz G (k - 1).toNat k k := by
  rw [show k.toNat = (k - 1).toNat + 1 by lia, lead_succ]; rfl

theorem lead_abs {G : List (List Int)} {n M : Int} (h : GramB G n M) (k : Int) (hk1 : 1 ≤ k) (hk2 : k ≤ n) :
    |lead (ent G) k.toNat| ≤ (n.toNat.factorial : Int) * M ^ n.toNat := by
  rw [lead_bz G k hk1]; exact bz_abs h _ k k (by lia) hk2 hk2

theorem lead_pos' {G : List (List Int)} {n M : Int} (h : GramB G n M) (k : Int) (hk2 : k ≤ n) :
    0 < lead (ent G) k.toNat := h.gram.lead_pos k.toNat (by lia)

theorem stage_eq (k a c r : Int) (h : min k (min (a - 1) (c - 1)) = r) : stage k a c = r.toNat := by
  unfold stage; rw [h]

theorem bz_zero (G : List (List Int)) (a c : Int) (ha : 1 ≤ a) (hc : 1 ≤ c) : bz G 0 a c = G⟦a⟧⟦c⟧ := by
  unfold bz; rw [bord_zero]; unfold ent; congr 2 <;> lia

theorem fl_bounds (n a c : Int) (h0 : 0 ≤ n) (ha1 : 1 ≤ a) (ha2 : a ≤ n) (hc1 : 1 ≤ c) (hc2 : c ≤ n) :
    1 ≤ (a - 1) * n + c ∧ (a - 1) * n + c ≤ n * n := by
  constructor <;> vjl_arith

theorem fl_inj (n a c a' c' : Int) (hc1 : 1 ≤ c) (hc2 : c ≤ n) (hc1' : 1 ≤ c') (hc2' : c' ≤ n)
    (h : (a - 1) * n + c = (a' - 1) * n + c') : a = a' ∧ c = c' := by
  have e : (a - a') * n = c' - c := by vjl_arith
  rcases lt_trichotomy a a' with hl | hl | hl
  · vjl_arith
  · subst hl; lia
  · vjl_arith

theorem fl_set (A : List Int) (n i j v a c : Int) (hlen : (A.length : Int) = n * n) (h0 : 0 ≤ n)
    (hi1 : 1 ≤ i) (hi2 : i ≤ n) (hj1 : 1 ≤ j) (hj2 : j ≤ n)
    (ha1 : 1 ≤ a) (ha2 : a ≤ n) (hc1 : 1 ≤ c) (hc2 : c ≤ n) :
    A⟦(i - 1) * n + j ↦ v⟧⟦(a - 1) * n + c⟧ = if a = i ∧ c = j then v else A⟦(a - 1) * n + c⟧ := by
  rw [idx_set]
  have b1 := fl_bounds n a c h0 ha1 ha2 hc1 hc2
  have b2 := fl_bounds n i j h0 hi1 hi2 hj1 hj2
  by_cases e : a = i ∧ c = j
  · obtain ⟨rfl, rfl⟩ := e
    rw [ite_eq_left (by lia), ite_eq_left (by lia), ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right e, ite_eq_right]
    intro h'
    exact e (fl_inj n a c i j hc1 hc2 hj1 hj2 (by lia))

theorem fl_i64 (n a c : Int) (h0 : 0 ≤ n) (ha1 : 1 ≤ a) (ha2 : a ≤ n) (hc1 : 1 ≤ c) (hc2 : c ≤ n)
    (hnn : n * n ≤ IntTy.i64.max / 2) : IntTy.i64.InRange ((a - 1) * n + c) := by
  have := fl_bounds n a c h0 ha1 ha2 hc1 hc2
  lia

theorem fl_row_i64 (n a : Int) (h0 : 0 ≤ n) (ha1 : 1 ≤ a) (ha2 : a ≤ n)
    (hnn : n * n ≤ IntTy.i64.max / 2) : IntTy.i64.InRange ((a - 1) * n) := by
  have h1 : 0 ≤ (a - 1) * n := mul_nonneg (by lia) h0
  have h2 : (a - 1) * n ≤ n * n := mul_le_mul_of_nonneg_right (by lia) h0
  lia

theorem fl_le (n a c i j : Int) (h0 : 0 ≤ n) (hai : a < i) (hc : c ≤ n) (hj : 0 ≤ j) :
    (a - 1) * n + c ≤ (i - 1) * n + j := by
  have : (a - 1) * n + n ≤ (i - 1) * n := by
    have := mul_le_mul_of_nonneg_right (show a ≤ i - 1 by lia) h0; vjl_arith
  lia

theorem fl_lt (n i j : Int) (h0 : 0 ≤ n) (hi : i ≤ n) (hj : j < n) : (i - 1) * n + j < n * n := by
  have := mul_le_mul_of_nonneg_right (show i - 1 ≤ n - 1 by lia) h0; vjl_arith

theorem le_of_two_sq (D : Int) (h2 : 2 * D * D ≤ IntTy.i64.max) : D ≤ IntTy.i64.max := by
  vjl_arith

theorem i64_mul (x y D : Int) (hx : |x| ≤ D) (hy : |y| ≤ D) (hD : 2 * D * D ≤ IntTy.i64.max) :
    |x * y| ≤ D * D ∧ IntTy.i64.InRange (x * y) := by
  have h : |x * y| ≤ D * D := by
    rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
  have : 0 ≤ D * D := (abs_nonneg _).trans h
  exact ⟨h, i64_of_abs (h.trans (by grind))⟩

theorem i64_sub (x y D : Int) (hx : |x| ≤ D * D) (hy : |y| ≤ D * D) (hD : 2 * D * D ≤ IntTy.i64.max) :
    IntTy.i64.InRange (x - y) := by
  rw [abs_le] at hx hy; rw [inRange_i64]; constructor <;> grind

theorem step_val (G : List (List Int)) (k i j : Int) (hk : 1 ≤ k)
    (hpos : lead (ent G) (k - 1).toNat ≠ 0) :
    (lead (ent G) k.toNat * bz G (k - 1).toNat i (j + 1) - bz G (k - 1).toNat i k * bz G (k - 1).toNat k (j + 1)).tdiv
      (lead (ent G) (k - 1).toNat) = bz G k.toNat i (j + 1) := by
  unfold bz
  rw [show k.toNat = (k - 1).toNat + 1 by lia, lead_succ]
  exact bareiss_step _ _ _ _ hpos

theorem col_facts {G : List (List Int)} {n M k prev i akk aik j : Int} {A : List Int} (hM : GramB G n M)
    (h : BarCol G n k prev i akk aik j A) (hj : j < n) :
    let D := (n.toNat.factorial : Int) * M ^ n.toNat
    |akk| ≤ D ∧ |aik| ≤ D ∧ |A⟦(i - 1) * n + (j + 1)⟧| ≤ D ∧ |A⟦(k - 1) * n + (j + 1)⟧| ≤ D ∧ prev ≠ 0 ∧
      (akk * A⟦(i - 1) * n + (j + 1)⟧ - aik * A⟦(k - 1) * n + (j + 1)⟧).tdiv prev = bz G k.toNat i (j + 1) ∧
      |bz G k.toNat i (j + 1)| ≤ D ∧ 2 * D * D ≤ IntTy.i64.max := by
  intro D
  obtain ⟨lo, hi, ihi, jlo, jhi, hlen, hprev, hakk, haik, hA⟩ := h
  have hx := hA i (mem_irange.mpr ⟨by vjl_lia, ihi⟩) (j + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
  rw [ite_eq_right (by vjl_lia), stage_eq _ _ _ (k - 1) (by vjl_lia)] at hx
  have hy := hA k (mem_irange.mpr ⟨lo, by vjl_lia⟩) (j + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩)
  rw [ite_eq_left (by vjl_lia), stage_eq _ _ _ (k - 1) (by vjl_lia)] at hy
  have hp : prev ≠ 0 := by rw [hprev]; exact (lead_pos' hM (k - 1) (by vjl_lia)).ne'
  refine ⟨by rw [hakk]; exact lead_abs hM k lo (by vjl_lia),
    by rw [haik]; exact bz_abs hM _ i k (by vjl_lia) ihi (by vjl_lia),
    by rw [hx]; exact bz_abs hM _ i (j + 1) (by vjl_lia) ihi (by vjl_lia),
    by rw [hy]; exact bz_abs hM _ k (j + 1) (by vjl_lia) (by vjl_lia) (by vjl_lia), hp,
    by rw [hx, hy, hakk, haik, hprev]; exact step_val G k i j lo (by rw [← hprev]; exact hp),
    bz_abs hM _ i (j + 1) (by vjl_lia) ihi (by vjl_lia), gb_D hM⟩

theorem _root_.IsometryBacktrack.bareiss.proof : IsometryBacktrack.bareiss.Obligations := by
  vjl_vc
  all_goals vjl_unfold
  all_goals obtain ⟨M, hM⟩ := pre
  all_goals have hnn := gb_nn hM
  all_goals have hn0 := hM.nonneg
  all_goals obtain ⟨hGl, hGr⟩ := gb_rows hM
  case «bareiss.entry.inv.loop1.hi» => exact hn0
  case «bareiss.loop1.inv.loop2.hlen» => rw [hlen]; ring
  case «bareiss.loop1.inv.loop2.hA» =>
    intro a ha c hc h
    rw [mem_irange] at ha hc
    exact hA a (mem_irange.mpr ⟨ha.1, by vjl_lia⟩) c (mem_irange.mpr hc)
  case «bareiss.loop1.inv.loop3.hlen» => rw [hlen, show i = n by vjl_lia]
  case «bareiss.loop1.inv.loop3.hprev» => show (1 : Int) = lead (ent G) 0; rw [lead_zero]
  case «bareiss.loop1.inv.loop3.hA» =>
    intro a ha c hc
    rw [mem_irange] at ha hc
    rw [stage_eq 0 a c 0 (by vjl_lia), show Int.toNat 0 = 0 from rfl, bz_zero G a c ha.1 hc.1]
    exact hA a (mem_irange.mpr ⟨ha.1, by vjl_lia⟩) c (mem_irange.mpr hc)
  case «bareiss.loop2.bounds.G[j]» =>
    have := hGr i (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩); vjl_lia
  case «bareiss.loop2.overflow(A)» =>
    have := fl_lt n i j hn0 hi ‹_›
    have dimension := hM.dimension_le
    have cells := mul_self_le_mul_self hn0 dimension
    have small : (A.length : Int) < 144 := by vjl_lia
    exact small.trans_le (by decide)
  case «bareiss.loop2.inv.loop2.hA» =>
    intro a ha c hc h
    rw [mem_irange] at ha hc
    by_cases e : a = i ∧ c = j + 1
    · obtain ⟨rfl, rfl⟩ := e
      rw [idx_append_right _ _ _ (by vjl_lia), show (a - 1) * n + (j + 1) - (A.length : Int) = 1 by vjl_lia]
      rfl
    · have hle : (a - 1) * n + c ≤ (A.length : Int) := by
        rw [hlen]
        rcases lt_or_eq_of_le ha.2 with hl | hl
        · exact fl_le n a c i j hn0 hl hc.2 jlo
        · subst hl; vjl_lia
      rw [idx_append_left _ _ _ (fl_bounds n a c hn0 ha.1 (by vjl_lia) hc.1 hc.2).1 hle]
      exact hA a (mem_irange.mpr ha) c (mem_irange.mpr hc) (by vjl_lia)
  case «bareiss.loop2.inv.loop1.hlen» => rw [hlen, show j = n by vjl_lia]; ring
  case «bareiss.loop2.inv.loop1.hA» =>
    intro a ha c hc
    exact hA a ha c hc (Or.inr (by rw [mem_irange] at hc; vjl_lia))
  case «bareiss.loop3.overflow.mul(k,n)» => exact fl_row_i64 n _ hn0 (by vjl_lia) (by vjl_lia) hnn
  case «bareiss.loop3.overflow.add(k,n)» => exact fl_i64 n _ _ hn0 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) hnn
  case «bareiss.loop3.bounds.A[k,n]» => rw [hlen]; exact fl_bounds n _ _ hn0 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)
  case «bareiss.loop3.inv.loop4.hprev» => rw [hprev, show k + 1 - 1 = k by vjl_lia]
  case «bareiss.loop3.inv.loop4.hakk» =>
    rw [hA (k + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩) (k + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩),
      stage_eq k (k + 1) (k + 1) k (by vjl_lia), lead_bz G (k + 1) (by vjl_lia), show k + 1 - 1 = k by vjl_lia]
  case «bareiss.loop3.inv.loop4.hA» =>
    intro a ha c hc
    rw [hA a ha c hc]; rw [mem_irange] at ha hc
    congr 1; unfold stage; congr 1; split_ifs <;> vjl_lia
  case «bareiss.loop3.post(A)» =>
    refine ⟨hlen, fun a ha c hc => ?_⟩
    rw [mem_irange] at ha hc
    rw [hA a (mem_irange.mpr ha) c (mem_irange.mpr ⟨by vjl_lia, hc.2⟩), stage_eq k a c (a - 1) (by vjl_lia)]; rfl
  case «bareiss.loop4.overflow.mul(i,n)» => exact fl_row_i64 n _ hn0 (by vjl_lia) (by vjl_lia) hnn
  case «bareiss.loop4.overflow.add(i,n,k)» => exact fl_i64 n _ _ hn0 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) hnn
  case «bareiss.loop4.bounds.A[i,n,k]» => rw [hlen]; exact fl_bounds n _ _ hn0 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)
  case «bareiss.loop4.inv.loop5.haik» =>
    rw [hA (i + 1) (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩) k (mem_irange.mpr ⟨by vjl_lia, by vjl_lia⟩),
      ite_eq_right (by vjl_lia), stage_eq _ _ _ (k - 1) (by vjl_lia)]
  case «bareiss.loop4.inv.loop5.hA» =>
    intro a ha c hc
    rw [hA a ha c hc]; rw [mem_irange] at ha hc
    congr 1; unfold stage; congr 1; split_ifs <;> vjl_lia
  case «bareiss.loop4.inv.loop3.hA» =>
    intro a ha c hc
    rw [hA a ha c hc]; rw [mem_irange] at ha hc
    congr 1; unfold stage; congr 1; split_ifs <;> vjl_lia
  case «bareiss.loop5.overflow.mul(i,n)» => exact fl_row_i64 n _ hn0 (by vjl_lia) (by vjl_lia) hnn
  case «bareiss.loop5.overflow.add(i,n,j)» => exact fl_i64 n _ _ hn0 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) hnn
  case «bareiss.loop5.bounds.A[i,n,j]» => rw [hlen]; exact fl_bounds n _ _ hn0 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)
  case «bareiss.loop5.overflow.mul(k,n)» => exact fl_row_i64 n _ hn0 (by vjl_lia) (by vjl_lia) hnn
  case «bareiss.loop5.overflow.add(k,n,j)» => exact fl_i64 n _ _ hn0 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia) hnn
  case «bareiss.loop5.bounds.A[k,n,j]» => rw [hlen]; exact fl_bounds n _ _ hn0 (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)
  case «bareiss.loop5.overflow.mul(akk,A,i)» =>
    obtain ⟨h1, -, h3, -, -, -, -, hD⟩ := col_facts hM ⟨lo, hi, ihi, jlo, jhi, hlen, hprev, hakk, haik, hA⟩ (by vjl_lia)
    exact (i64_mul _ _ _ h1 h3 hD).2
  case «bareiss.loop5.overflow.mul(aik,A,k)» =>
    obtain ⟨-, h2, -, h4, -, -, -, hD⟩ := col_facts hM ⟨lo, hi, ihi, jlo, jhi, hlen, hprev, hakk, haik, hA⟩ (by vjl_lia)
    exact (i64_mul _ _ _ h2 h4 hD).2
  case «bareiss.loop5.overflow.sub(akk,A,i)» =>
    obtain ⟨h1, h2, h3, h4, -, -, -, hD⟩ := col_facts hM ⟨lo, hi, ihi, jlo, jhi, hlen, hprev, hakk, haik, hA⟩ (by vjl_lia)
    exact i64_sub _ _ _ (i64_mul _ _ _ h1 h3 hD).1 (i64_mul _ _ _ h2 h4 hD).1 hD
  case «bareiss.loop5.div(akk,A,i)» =>
    obtain ⟨-, -, -, -, hp, hv, hb, hD⟩ := col_facts hM ⟨lo, hi, ihi, jlo, jhi, hlen, hprev, hakk, haik, hA⟩ (by vjl_lia)
    refine ⟨hp, ?_⟩
    rw [hv]
    exact i64_of_abs (hb.trans (le_of_two_sq _ hD))
  case «bareiss.loop5.inv.loop5.hA» =>
    obtain ⟨-, -, -, -, -, hv, -, -⟩ := col_facts hM ⟨lo, hi, ihi, jlo, jhi, hlen, hprev, hakk, haik, hA⟩ (by vjl_lia)
    intro a ha c hc
    rw [mem_irange] at ha hc
    rw [fl_set A n i (j + 1) _ a c hlen hn0 (by vjl_lia) ihi (by vjl_lia) (by vjl_lia) ha.1 ha.2 hc.1 hc.2]
    by_cases e : a = i ∧ c = j + 1
    · rw [ite_eq_left e]
      obtain ⟨rfl, rfl⟩ := e
      rw [hv, ite_eq_left (Or.inr ⟨rfl, le_refl _⟩), stage_eq k a (j + 1) k (by vjl_lia)]
    · rw [ite_eq_right e, hA a (mem_irange.mpr ha) c (mem_irange.mpr hc)]
      congr 1; unfold stage; congr 1; split_ifs <;> vjl_lia
  case «bareiss.loop5.inv.loop4.hA» =>
    intro a ha c hc
    rw [hA a ha c hc]; rw [mem_irange] at ha hc
    congr 1; unfold stage; congr 1; split_ifs <;> vjl_lia
  all_goals vjl_close2

end IsometryBacktrack.PB
