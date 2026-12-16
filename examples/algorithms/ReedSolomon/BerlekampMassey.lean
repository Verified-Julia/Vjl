/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import ReedSolomon.KeyEquation

open Polynomial

noncomputable section

namespace ReedSolomon

variable {F : Type*} [Field F]

structure BMInvariant (s : F[X]) (n span : ℕ) (cur backup : KeyPair F) (den : F) : Prop where
  span_le : span ≤ n
  normalized : cur.locator.coeff 0 = 1
  earlier_zero : backup.locator.coeff 0 = 0
  cur_valid : cur.valid s n
  backup_valid : backup.valid s n
  cur_bounded : cur.bounded span
  backup_bounded : backup.bounded (n + 1 - span)
  previous : (backup.residual s).coeff n = den
  nonzero : den ≠ 0
  minimal : ∀ {N k} {a : KeyPair F}, n ≤ N → LocatorSolution s N k a → span ≤ k

namespace BMInvariant

variable {s : F[X]} {n span : ℕ} {a b : KeyPair F} {den : F}

theorem initial (s : F[X]) :
    BMInvariant s 0 0 ⟨1, 0⟩ ⟨X, -1⟩ 1 := by
  constructor
  · exact le_rfl
  · simp
  · simp
  · simp [KeyPair.valid]
  · simp [KeyPair.valid]
  · simp [KeyPair.bounded]
  · simp [KeyPair.bounded]
  · simp [KeyPair.residual]
  · exact one_ne_zero
  · intros; exact Nat.zero_le _

theorem discrepancy (h : BMInvariant s n span a b den) :
    (a.residual s).coeff n = (a.locator * s).coeff n := by
  simp [KeyPair.residual, (degree_lt_iff_coeff_zero _ _).mp h.cur_bounded.2 n h.span_le]

private theorem bounded_mono {a : KeyPair F} {l k : ℕ} (h : a.bounded l) (hk : l ≤ k) :
    a.bounded k :=
  ⟨h.1.trans hk, h.2.trans_le (WithBot.coe_le_coe.mpr hk)⟩

private theorem bounded_correct {a b : KeyPair F} {k : ℕ} (ha : a.bounded k)
    (hb : b.bounded k) (v : F) : (a.reduce b (C v)).bounded k := by
  constructor
  · exact (natDegree_sub_le _ _).trans (max_le ha.1 ((natDegree_C_mul_le _ _).trans hb.1))
  · apply (degree_sub_le _ _).trans_lt
    by_cases zero : v = 0
    · simpa [zero] using ha.2
    · exact max_lt ha.2 (by simpa [degree_C_mul zero] using hb.2)

private theorem bounded_shift {a : KeyPair F} {l : ℕ} (h : a.bounded l) :
    (a.scale X).bounded (l + 1) := by
  constructor
  · change (X * a.locator).natDegree ≤ l + 1
    calc
      _ ≤ (X : F[X]).natDegree + a.locator.natDegree := natDegree_mul_le
      _ ≤ l + 1 := by simpa [Nat.add_comm] using Nat.add_le_add_right h.1 1
  · simpa [KeyPair.scale, Nat.add_comm] using
      KeyPair.degree_mul_lt_of_le_of_lt (p := (X : F[X])) (m := 1) (by simp) h.2

private theorem shifted_discrepancy (a : KeyPair F) (s : F[X]) (n : ℕ) :
    ((a.scale X).residual s).coeff (n + 1) = (a.residual s).coeff n := by
  rw [KeyPair.residual_scale]
  simp [coeff_X_mul]

private theorem corrected_valid (h : BMInvariant s n span a b den) :
    (a.reduce b (C ((a.residual s).coeff n / den))).valid s (n + 1) := by
  apply KeyPair.valid_succ (KeyPair.valid_reduce h.cur_valid h.backup_valid _)
  rw [KeyPair.residual_reduce, coeff_sub, coeff_C_mul, h.previous, div_mul_cancel₀ _ h.nonzero,
    sub_self]

private theorem corrected_normal (h : BMInvariant s n span a b den) (v : F) :
    (a.reduce b (C v)).locator.coeff 0 = 1 := by
  simp [KeyPair.reduce, h.normalized, h.earlier_zero]

theorem zero_discrepancy (h : BMInvariant s n span a b den) (hz : (a.residual s).coeff n = 0) :
    BMInvariant s (n + 1) span a (b.scale X) den := by
  have hn := h.span_le
  refine ⟨by lia, h.normalized, by simp [KeyPair.scale],
    KeyPair.valid_succ h.cur_valid hz, KeyPair.valid_shift h.backup_valid, h.cur_bounded,
    ?_, (shifted_discrepancy ..).trans h.previous, h.nonzero, ?_⟩
  · have eq : n + 1 - span + 1 = n + 1 + 1 - span := by lia
    rw [← eq]
    exact bounded_shift h.backup_bounded
  · intro N k ans hn sol
    exact h.minimal (by lia) sol

theorem update (h : BMInvariant s n span a b den) (long : n < 2 * span) :
    BMInvariant s (n + 1) span (a.reduce b (C ((a.residual s).coeff n / den)))
      (b.scale X) den := by
  have hn := h.span_le
  refine ⟨by lia, corrected_normal h _, by simp [KeyPair.scale],
    corrected_valid h, KeyPair.valid_shift h.backup_valid, ?_, ?_,
    (shifted_discrepancy ..).trans h.previous, h.nonzero, ?_⟩
  · exact bounded_correct h.cur_bounded (bounded_mono h.backup_bounded (by lia)) _
  · have eq : n + 1 - span + 1 = n + 1 + 1 - span := by lia
    rw [← eq]
    exact bounded_shift h.backup_bounded
  · intro N k ans hn sol
    exact h.minimal (by lia) sol

theorem increase (h : BMInvariant s n span a b den) (short : 2 * span ≤ n)
    (hd : (a.residual s).coeff n ≠ 0) :
    BMInvariant s (n + 1) (n + 1 - span)
      (a.reduce b (C ((a.residual s).coeff n / den))) (a.scale X) ((a.residual s).coeff n) := by
  refine ⟨by lia, corrected_normal h _, by simp [KeyPair.scale], corrected_valid h,
    KeyPair.valid_shift h.cur_valid, ?_, ?_, shifted_discrepancy .., hd, ?_⟩
  · exact bounded_correct (bounded_mono h.cur_bounded (by lia)) h.backup_bounded _
  · have eq : n + 1 + 1 - (n + 1 - span) = span + 1 := by lia
    rw [eq]
    exact bounded_shift h.cur_bounded
  · intro N k ans hn sol
    have lower := KeyPair.order_lt_of_discrepancy h.cur_valid (KeyPair.valid_shorter hn sol.valid)
      h.cur_bounded sol.bounded sol.normalized hd
    lia

theorem finish (h : BMInvariant s n span a b den) {k : ℕ} {ans : KeyPair F}
    (sol : LocatorSolution s n k ans) (enough : 2 * k ≤ n) : a.locator = ans.locator := by
  have small := h.minimal (le_refl n) sol
  exact sol.eq_of_bounded h.cur_valid h.cur_bounded small (by lia) h.normalized

end BMInvariant

end ReedSolomon
