/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.AbsoluteValue
import Mathlib.Data.Nat.Digits.Lemmas
import Mathlib.Data.Int.Sqrt
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FinCases
import Gen.IsometryBacktrack
import Vjl.Proof.Logic.Verify

open IsometryBacktrack.Specs renaming adj_trace → specAdjTrace
open IsometryBacktrack.Specs.adj_trace renaming ok → specAdjTraceDefined
open IsometryBacktrack.Specs renaming cube → specCube
open IsometryBacktrack.Specs.cube renaming ok → specCubeDefined
open IsometryBacktrack.Specs renaming delete → specDelete
open IsometryBacktrack.Specs.delete renaming ok → specDeleteDefined
open IsometryBacktrack.Specs renaming det → specDet
open IsometryBacktrack.Specs.det renaming ok → specDetDefined
open IsometryBacktrack.Specs renaming fact → specFact
open IsometryBacktrack.Specs renaming gram_ok → specGramOk
open IsometryBacktrack.Specs renaming isometric → specIsometric
open IsometryBacktrack.Specs.isometric renaming f → specIsometricFalse
open IsometryBacktrack.Specs renaming isometry_in_box → specIsometryInBox
open IsometryBacktrack.Specs.isometry_in_box renaming f → specIsometryInBoxFalse
open IsometryBacktrack.Specs renaming leading → specLeading
open IsometryBacktrack.Specs renaming radius → specRadius
open IsometryBacktrack.Specs.radius renaming ok → specRadiusDefined
open IsometryBacktrack.Specs renaming small → specSmall
open IsometryBacktrack.Specs renaming square → specSquare
open IsometryBacktrack.Specs renaming trace → specTrace
open IsometryBacktrack.Specs.trace renaming ok → specTraceDefined
open IsometryBacktrack.Specs renaming transform → specTransform
open IsometryBacktrack.Specs.transform renaming ok → specTransformDefined

set_option autoImplicit false

open Vjl IsometryBacktrack

noncomputable section

namespace IsoMath

open Matrix Finset

def ent (A : List (List Int)) (a b : ℕ) : ℤ := A⟦(a : ℤ) + 1⟧⟦(b : ℤ) + 1⟧

def toM (A : List (List Int)) (n : ℕ) : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun a b => ent A a b

theorem sum_range_list {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℕ → M) :
    ((List.range n).map f).sum = ∑ k : Fin n, f k := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.range_succ, List.map_append, List.sum_append, ih, Fin.sum_univ_castSucc]; simp

theorem sum_irange {M : Type*} [AddCommMonoid M] (n : ℕ) (f : ℤ → M) :
    ((irange 1 (n : ℤ)).map f).sum = ∑ k : Fin n, f ((k : ℤ) + 1) := by
  rw [irange_one_natCast, List.map_map, sum_range_list]; rfl

theorem idx_map_irange_nat {α : Type*} [Inhabited α] (n p : ℕ) (f : ℤ → α) (hp : p < n) :
    ((irange 1 (n : ℤ)).map f)⟦(p : ℤ) + 1⟧ = f ((p : ℤ) + 1) := by
  rw [irange_one_natCast, List.map_map]
  simp [idx, List.getD_eq_getElem?_getD, hp]

theorem length_map_irange_nat {α : Type*} (n : ℕ) (f : ℤ → α) :
    ((irange 1 (n : ℤ)).map f).length = n := by
  rw [irange_one_natCast]; simp

theorem ent_delete (A : List (List Int)) (n : ℕ) (i j : Fin (n + 1)) (p q : Fin n) :
    ent (specDelete A ((i : ℤ) + 1) ((j : ℤ) + 1) ((n : ℤ) + 1)) p q = ent A (i.succAbove p) (j.succAbove q) := by
  unfold ent specDelete
  rw [show ((n : ℤ) + 1 - 1) = (n : ℤ) by ring, idx_map_irange_nat _ _ _ p.isLt, idx_map_irange_nat _ _ _ q.isLt]
  congr 2
  · rcases Fin.lt_or_le (Fin.castSucc p) i with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      have : (p : ℕ) < i := h
      simp only [Fin.val_castSucc]; rw [ite_eq_left (by lia)]
    · rw [Fin.succAbove_of_le_castSucc _ _ h]
      have : (i : ℕ) ≤ p := h
      simp only [Fin.val_succ]; rw [ite_eq_right (by lia)]; push_cast; ring
  · rcases Fin.lt_or_le (Fin.castSucc q) j with h | h
    · rw [Fin.succAbove_of_castSucc_lt _ _ h]
      have : (q : ℕ) < j := h
      simp only [Fin.val_castSucc]; rw [ite_eq_left (by lia)]
    · rw [Fin.succAbove_of_le_castSucc _ _ h]
      have : (j : ℕ) ≤ q := h
      simp only [Fin.val_succ]; rw [ite_eq_right (by lia)]; push_cast; ring

theorem toM_delete (A : List (List Int)) (n : ℕ) (i j : Fin (n + 1)) :
    toM (specDelete A ((i : ℤ) + 1) ((j : ℤ) + 1) ((n : ℤ) + 1)) n =
      (toM A (n + 1)).submatrix i.succAbove j.succAbove := by
  ext p q; exact ent_delete A n i j p q

theorem det_eq (n : ℕ) (A : List (List Int)) : specDet A n = (toM A n).det := by
  induction n generalizing A with
  | zero => rw [specDet]; simp
  | succ n ih =>
    rw [specDet, ite_eq_right (by lia), Matrix.det_succ_row_zero, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; rfl,
      ← Nat.cast_succ, sum_irange]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 := toM_delete A n 0 j
    simp only [Fin.val_zero, Nat.cast_zero, zero_add, Fin.succAbove_zero] at h1
    rw [show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring, ih, Nat.cast_succ, h1]
    rw [show ((j : ℤ) + 1 + 1).toNat = (j : ℕ) + 2 by lia, pow_add]
    simp [toM, ent]

theorem toM_transform (U G : List (List Int)) (n : ℕ) :
    toM (specTransform U G n) n = toM U n * toM G n * (toM U n)ᵀ := by
  ext i k
  simp only [toM, ent, specTransform, Matrix.mul_apply, Matrix.transpose_apply, Matrix.of_apply]
  rw [idx_map_irange_nat _ _ _ i.isLt, idx_map_irange_nat _ _ _ k.isLt, sum_irange]
  simp_rw [sum_irange, Finset.sum_mul]
  rw [Finset.sum_comm]

theorem det_transform (U G : List (List Int)) (n : ℕ) :
    specDet (specTransform U G n) n = specDet U n ^ 2 * specDet G n := by
  rw [det_eq, det_eq, det_eq, toM_transform, det_mul, det_mul, det_transpose]; ring

theorem det_unimodular (U GM GL : List (List Int)) (n : ℕ) (h : specTransform U GM n = GL)
    (hM : 0 < specDet GM n) : specDet GL n = specDet GM n ↔ specDet U n = 1 ∨ specDet U n = -1 := by
  rw [← h, det_transform]
  constructor
  · intro e
    have : specDet U n ^ 2 = 1 := by
      have := mul_right_cancel₀ (ne_of_gt hM) (e.trans (one_mul _).symm); exact this
    exact mul_self_eq_one_iff.mp (by rw [← sq]; exact this)
  · rintro (e | e) <;> rw [e] <;> ring

theorem unimodular_inv {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (h : A.det = 1 ∨ A.det = -1) :
    A * (A.det • A.adjugate) = 1 ∧ (A.det • A.adjugate) * A = 1 := by
  have hs : A.det * A.det = 1 := by rcases h with h | h <;> rw [h] <;> norm_num
  constructor
  · rw [Matrix.mul_smul, Matrix.mul_adjugate, smul_smul, hs, one_smul]
  · rw [Matrix.smul_mul, Matrix.adjugate_mul, smul_smul, hs, one_smul]

theorem form_transport {n : ℕ} (U G : Matrix (Fin n) (Fin n) ℤ) (y z : Fin n → ℤ) :
    (y ᵥ* U) ⬝ᵥ G *ᵥ (z ᵥ* U) = y ⬝ᵥ (U * G * Uᵀ) *ᵥ z := by
  rw [← Matrix.mulVec_transpose U z, Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec, Matrix.mulVec_mulVec,
    Matrix.mul_assoc]

theorem isometry_invertible (U GM GL : List (List Int)) (n : ℕ) (h : specTransform U GM n = GL)
    (hM : 0 < specDet GM n) (hd : specDet GL n = specDet GM n) :
    ∃ V : Matrix (Fin n) (Fin n) ℤ, toM U n * V = 1 ∧ V * toM U n = 1 := by
  have := (det_unimodular U GM GL n h hM).mp hd
  rw [det_eq] at this
  exact ⟨_, unimodular_inv _ this⟩

section Bordered

variable {R : Type*} [CommRing R]

def subm (g : ℕ → ℕ → R) (r c : ℕ → ℕ) (s : ℕ) : Matrix (Fin s) (Fin s) R :=
  Matrix.of fun a b => g (r a) (c b)

def bsel (m i : ℕ) : ℕ → ℕ := fun a => if a < m then a else i

def lead (g : ℕ → ℕ → R) (m : ℕ) : R := (subm g id id m).det

def bord (g : ℕ → ℕ → R) (m i j : ℕ) : R := (subm g (bsel m i) (bsel m j) (m + 1)).det

theorem lead_zero (g : ℕ → ℕ → R) : lead g 0 = 1 := by simp [lead]

theorem lead_succ (g : ℕ → ℕ → R) (m : ℕ) : lead g (m + 1) = bord g m m m := by
  unfold lead bord; congr 1; ext a b
  simp only [subm, bsel, Matrix.of_apply, id]
  have ha := a.isLt; have hb := b.isLt
  congr 1 <;> split_ifs <;> lia

theorem bord_zero (g : ℕ → ℕ → R) (i j : ℕ) : bord g 0 i j = g i j := by
  simp [bord, subm, bsel, Matrix.det_unique]

theorem bord_symm (g : ℕ → ℕ → R) (n m i j : ℕ) (hg : ∀ a b, a < n → b < n → g a b = g b a)
    (hm : m ≤ n) (hi : i < n) (hj : j < n) : bord g m i j = bord g m j i := by
  unfold bord; rw [← det_transpose]; congr 1; ext a b
  simp only [subm, bsel, Matrix.of_apply, Matrix.transpose_apply]
  have ha := a.isLt; have hb := b.isLt
  apply hg <;> split_ifs <;> lia

end Bordered

section Schur

variable {K : Type*} [Field K]

def schur (g : ℕ → ℕ → K) (m a b : ℕ) : K :=
  g a b - ∑ t : Fin m, (∑ s : Fin m, g a s * (subm g id id m)⁻¹ s t) * g t b

theorem bord_eq (g : ℕ → ℕ → K) (m a b : ℕ) (h : lead g m ≠ 0) :
    bord g m a b = lead g m * schur g m a b := by
  set P := subm g id id m
  have : Invertible P.det := invertibleOfNonzero h
  have : Invertible P := P.invertibleOfDetInvertible
  have e : (subm g (bsel m a) (bsel m b) (m + 1)).submatrix finSumFinEquiv finSumFinEquiv =
      Matrix.fromBlocks P (Matrix.of fun s (_ : Fin 1) => g s b) (Matrix.of fun (_ : Fin 1) t => g a t)
        (Matrix.of fun _ _ => g a b) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [P, subm, bsel, Fin.natAdd, Fin.castAdd, Fin.fin_one_eq_zero]
  unfold bord lead
  rw [← det_submatrix_equiv_self finSumFinEquiv, e, det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_fin_one]
  simp [schur, Matrix.mul_apply, P]

theorem bord_succ (g : ℕ → ℕ → K) (m i j : ℕ) (h : lead g m ≠ 0) :
    bord g (m + 1) i j = lead g m * (schur g m m m * schur g m i j - schur g m m j * schur g m i m) := by
  set P := subm g id id m
  have : Invertible P.det := invertibleOfNonzero h
  have : Invertible P := P.invertibleOfDetInvertible
  let f : Fin m ⊕ Fin 2 ≃ Fin (m + 1 + 1) := finSumFinEquiv
  have e : (subm g (bsel (m + 1) i) (bsel (m + 1) j) (m + 1 + 1)).submatrix f f =
      Matrix.fromBlocks P (Matrix.of fun s (y : Fin 2) => g s (![m, j] y))
        (Matrix.of fun (x : Fin 2) t => g (![m, i] x) t)
        (Matrix.of fun x y => g (![m, i] x) (![m, j] y)) := by
    ext x y
    rcases x with x | x <;> rcases y with y | y <;>
      simp [f, P, subm, bsel, Fin.natAdd, Fin.castAdd] <;> (try fin_cases x) <;> (try fin_cases y) <;> simp
  unfold bord lead
  rw [← det_submatrix_equiv_self f, e, det_fromBlocks₁₁, Matrix.invOf_eq_nonsing_inv,
    Matrix.det_fin_two]
  simp [schur, Matrix.mul_apply, P]

theorem sylvester_field (g : ℕ → ℕ → K) (m i j : ℕ) (h : lead g m ≠ 0) :
    lead g m * bord g (m + 1) i j = bord g m m m * bord g m i j - bord g m i m * bord g m m j := by
  rw [bord_succ g m i j h, bord_eq g m m m h, bord_eq g m i j h, bord_eq g m i m h, bord_eq g m m j h]
  ring

end Schur

section IntBordered

def castG (g : ℕ → ℕ → ℤ) : ℕ → ℕ → ℚ := fun a b => (g a b : ℚ)

theorem cast_det_sub (g : ℕ → ℕ → ℤ) (r c : ℕ → ℕ) (s : ℕ) :
    ((subm g r c s).det : ℚ) = (subm (castG g) r c s).det := by
  rw [show ((subm g r c s).det : ℚ) = (Int.castRingHom ℚ) (subm g r c s).det from rfl, RingHom.map_det]
  congr 1

theorem cast_lead (g : ℕ → ℕ → ℤ) (m : ℕ) : ((lead g m : ℤ) : ℚ) = lead (castG g) m := cast_det_sub _ _ _ _

theorem cast_bord (g : ℕ → ℕ → ℤ) (m i j : ℕ) : ((bord g m i j : ℤ) : ℚ) = bord (castG g) m i j :=
  cast_det_sub _ _ _ _

theorem sylvester (g : ℕ → ℕ → ℤ) (m i j : ℕ) (h : lead g m ≠ 0) :
    lead g m * bord g (m + 1) i j = bord g m m m * bord g m i j - bord g m i m * bord g m m j := by
  have := sylvester_field (castG g) m i j (by rw [← cast_lead]; exact_mod_cast h)
  rw [← cast_lead, ← cast_bord, ← cast_bord, ← cast_bord, ← cast_bord, ← cast_bord] at this
  exact_mod_cast this

theorem bareiss_step (g : ℕ → ℕ → ℤ) (m i j : ℕ) (h : lead g m ≠ 0) :
    (bord g m m m * bord g m i j - bord g m i m * bord g m m j).tdiv (lead g m) = bord g (m + 1) i j := by
  rw [← sylvester g m i j h, Int.mul_tdiv_cancel_left _ h]

variable (g : ℕ → ℕ → ℤ) (n : ℕ) (x : ℕ → ℤ)

def T (m : ℕ) : ℤ := ∑ i ∈ Ico m n, ∑ j ∈ Ico m n, bord g m i j * x i * x j

def W (m : ℕ) : ℤ := ∑ j ∈ Ico m n, bord g m m j * x j

theorem W_split (m : ℕ) (hm : m < n) :
    W g n x m = lead g (m + 1) * x m + ∑ j ∈ Ico (m + 1) n, bord g m m j * x j := by
  rw [W, Finset.sum_eq_sum_Ico_succ_bot hm, lead_succ]

theorem T_zero : T g n x 0 = ∑ i ∈ range n, ∑ j ∈ range n, g i j * x i * x j := by
  simp only [T, bord_zero, Nat.Ico_zero_eq_range]

theorem T_top : T g n x n = 0 := by simp [T]

theorem T_succ (hg : ∀ a b, a < n → b < n → g a b = g b a) (m : ℕ) (hm : m < n) (hl : lead g m ≠ 0) :
    lead g (m + 1) * T g n x m = W g n x m ^ 2 + lead g m * T g n x (m + 1) := by
  set s := ∑ j ∈ Ico (m + 1) n, bord g m m j * x j
  have hs : ∀ i ∈ Ico (m + 1) n, bord g m i m = bord g m m i := fun i hi =>
    bord_symm g n m i m hg hm.le (by simp at hi; lia) hm
  have hT : T g n x m = bord g m m m * x m * x m + 2 * x m * s +
      ∑ i ∈ Ico (m + 1) n, ∑ j ∈ Ico (m + 1) n, bord g m i j * x i * x j := by
    unfold T
    rw [sum_eq_sum_Ico_succ_bot hm, sum_eq_sum_Ico_succ_bot hm]
    simp_rw [sum_eq_sum_Ico_succ_bot hm]
    rw [sum_add_distrib]
    have e1 : ∑ j ∈ Ico (m + 1) n, bord g m m j * x m * x j = x m * s := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ i ∈ Ico (m + 1) n, bord g m i m * x i * x m = x m * s := by
      rw [mul_sum]; exact sum_congr rfl fun j hj => by rw [hs j hj]; ring
    rw [e1, e2]; ring
  have hT1 : lead g m * T g n x (m + 1) =
      bord g m m m * ∑ i ∈ Ico (m + 1) n, ∑ j ∈ Ico (m + 1) n, bord g m i j * x i * x j - s * s := by
    unfold T
    rw [mul_sum, mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := sylvester g m i j hl
    rw [hs i hi] at this
    linear_combination x i * x j * this
  rw [hT, W_split g n x m hm, lead_succ]
  linear_combination (-1 : ℤ) * hT1

theorem T_exact (hg : ∀ a b, a < n → b < n → g a b = g b a) (m : ℕ) (hm : m < n) (hl : lead g m ≠ 0)
    (hl' : lead g (m + 1) ≠ 0) :
    (lead g m * T g n x (m + 1) + W g n x m * W g n x m).tdiv (lead g (m + 1)) = T g n x m := by
  rw [← sq, add_comm, ← T_succ g n x hg m hm hl, Int.mul_tdiv_cancel_left _ hl']

variable (hg : ∀ a b, a < n → b < n → g a b = g b a) (hpos : ∀ m ≤ n, 0 < lead g m)
include hg hpos

theorem T_nonneg (m : ℕ) (hm : m ≤ n) : 0 ≤ T g n x m := by
  suffices H : ∀ k m, n - m = k → m ≤ n → 0 ≤ T g n x m from H _ m rfl hm
  intro k
  induction k with
  | zero => intro m h1 h2; obtain rfl : m = n := by lia
            simp [T_top]
  | succ k ih =>
    intro m h1 h2
    have hT1 := ih (m + 1) (by lia) (by lia)
    have e := T_succ g n x hg m (by lia) (hpos m (by lia)).ne'
    have hL1 := hpos (m + 1) (by lia)
    have hL0 := hpos m (by lia)
    refine (mul_nonneg_iff_of_pos_left hL1).mp ?_
    rw [e]; exact add_nonneg (sq_nonneg _) (mul_nonneg hL0.le hT1)

theorem T_le (m : ℕ) (hm : m ≤ n) : T g n x m ≤ lead g m * T g n x 0 := by
  induction m with
  | zero => simp [lead_zero]
  | succ m ih =>
    have e := T_succ g n x hg m (by lia) (hpos m (by lia)).ne'
    have hL1 := hpos (m + 1) hm
    have hL0 := hpos m (by lia)
    have h2 := mul_le_mul_of_nonneg_left (ih (by lia)) hL1.le
    refine le_of_mul_le_mul_left ?_ hL0
    vjl_arith [sq_nonneg (W g n x m)]

theorem W_sq_le (b : ℤ) (hb : T g n x 0 ≤ b) (m : ℕ) (hm : m < n) :
    W g n x m ^ 2 ≤ lead g m * (b * lead g (m + 1) - T g n x (m + 1)) := by
  have e := T_succ g n x hg m hm (hpos m hm.le).ne'
  have hL1 := hpos (m + 1) hm
  have hL0 := hpos m hm.le
  have h1 := T_le g n x hg hpos m hm.le
  have h2 := mul_le_mul_of_nonneg_left (h1.trans (mul_le_mul_of_nonneg_left hb hL0.le)) hL1.le
  grind

theorem T_pos (m : ℕ) (hm : m ≤ n) (hx : ∃ j, m ≤ j ∧ j < n ∧ x j ≠ 0) : 0 < T g n x m := by
  suffices H : ∀ k m, n - m = k → m ≤ n → (∃ j, m ≤ j ∧ j < n ∧ x j ≠ 0) → 0 < T g n x m from
    H _ m rfl hm hx
  intro k
  induction k with
  | zero => intro m h1 h2 hx; obtain ⟨j, h3, h4, _⟩ := hx; lia
  | succ k ih =>
    intro m h1 h2 hx
    have e := T_succ g n x hg m (by lia) (hpos m (by lia)).ne'
    have hL1 := hpos (m + 1) (by lia)
    have hL0 := hpos m (by lia)
    have hT1 := T_nonneg g n x hg hpos (m + 1) (by lia)
    refine (mul_pos_iff_of_pos_left hL1).mp ?_
    rw [e]
    by_cases hj : ∃ j, m + 1 ≤ j ∧ j < n ∧ x j ≠ 0
    · have := ih (m + 1) (by lia) (by lia) hj
      exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hL0 this)
    · push Not at hj
      obtain ⟨j, h3, h4, h5⟩ := hx
      have hjm : j = m := by by_contra hne; exact h5 (hj j (by lia) h4)
      subst hjm
      have hW : W g n x j = lead g (j + 1) * x j := by
        rw [W_split g _ x j (by lia), add_eq_left]
        exact sum_eq_zero fun i hi => by simp at hi; rw [hj i (by lia) (by lia), mul_zero]
      rw [hW]
      exact add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (mul_ne_zero hL1.ne' h5)) (mul_nonneg hL0.le hT1)

theorem form_pos (hx : ∃ j, j < n ∧ x j ≠ 0) : 0 < ∑ i ∈ range n, ∑ j ∈ range n, g i j * x i * x j := by
  rw [← T_zero]
  obtain ⟨j, h1, h2⟩ := hx
  exact T_pos g n x hg hpos 0 (Nat.zero_le _) ⟨j, Nat.zero_le _, h1, h2⟩

theorem form_nonneg : 0 ≤ ∑ i ∈ range n, ∑ j ∈ range n, g i j * x i * x j := by
  rw [← T_zero]; exact T_nonneg g n x hg hpos 0 (Nat.zero_le _)

theorem T_le_of_W (b : ℤ) (m : ℕ) (hm : m < n)
    (hw : W g n x m ^ 2 ≤ lead g m * (b * lead g (m + 1) - T g n x (m + 1))) : T g n x m ≤ lead g m * b := by
  have e := T_succ g n x hg m hm (hpos m hm.le).ne'
  have hL1 := hpos (m + 1) hm
  refine le_of_mul_le_mul_left ?_ hL1
  grind

end IntBordered

section Box

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)

theorem form_symm (hs : Mᵀ = M) (u v : Fin n → ℤ) : v ⬝ᵥ M *ᵥ u = u ⬝ᵥ M *ᵥ v := by
  rw [Matrix.dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hs]

theorem cauchy_schwarz (hs : Mᵀ = M) (hp : ∀ x, 0 ≤ x ⬝ᵥ M *ᵥ x) (u v : Fin n → ℤ)
    (hv : 0 < v ⬝ᵥ M *ᵥ v) : (u ⬝ᵥ M *ᵥ v) ^ 2 ≤ (u ⬝ᵥ M *ᵥ u) * (v ⬝ᵥ M *ᵥ v) := by
  set a := v ⬝ᵥ M *ᵥ v
  set β := u ⬝ᵥ M *ᵥ v
  have h := hp (a • u - β • v)
  simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, dotProduct_sub, sub_dotProduct, dotProduct_smul,
    smul_dotProduct, smul_eq_mul] at h
  rw [form_symm M hs u v] at h
  have : 0 ≤ a * (a * (u ⬝ᵥ M *ᵥ u) - β ^ 2) := by grind
  vjl_arith [(mul_nonneg_iff_of_pos_left hv).mp this]

theorem box (hs : Mᵀ = M) (hpd : ∀ x, x ≠ 0 → 0 < x ⬝ᵥ M *ᵥ x) (hd : 0 < M.det) (x : Fin n → ℤ) (j : Fin n) :
    0 < M.adjugate j j ∧ x j ^ 2 * M.det ≤ (x ⬝ᵥ M *ᵥ x) * M.adjugate j j := by
  have hp : ∀ x, 0 ≤ x ⬝ᵥ M *ᵥ x := fun x => by
    by_cases h : x = 0
    · simp [h]
    · exact (hpd x h).le
  set w := M.adjugate *ᵥ Pi.single j 1
  have hMw : M *ᵥ w = M.det • Pi.single j 1 := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hxw : x ⬝ᵥ M *ᵥ w = M.det * x j := by
    rw [hMw, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
  have hww : w ⬝ᵥ M *ᵥ w = M.det * M.adjugate j j := by
    rw [hMw, dotProduct_smul, dotProduct_single, mul_one, smul_eq_mul]
    simp [w, Matrix.mulVec_single]
  have hw0 : w ≠ 0 := by
    intro h0
    have := congrFun hMw j
    rw [h0, Matrix.mulVec_zero] at this
    simp at this
    exact hd.ne' this.symm
  have hpos := hpd w hw0
  rw [hww] at hpos
  have hadj : 0 < M.adjugate j j := (mul_pos_iff_of_pos_left hd).mp hpos
  refine ⟨hadj, ?_⟩
  have cs := cauchy_schwarz M hs hp x w (by rw [hww]; exact hpos)
  rw [hxw, hww] at cs
  refine le_of_mul_le_mul_left ?_ hd
  vjl_arith

end Box

section Spec

def Sq (A : List (List Int)) (n : ℕ) : Prop :=
  A.length = n ∧ ∀ a : ℕ, a < n → (A⟦(a : ℤ) + 1⟧).length = n

theorem nat_of_mem {i : ℤ} {n : ℤ} (h : i ∈ irange 1 n) : ∃ a : ℕ, i = (a : ℤ) + 1 ∧ (a : ℤ) < n :=
  ⟨(i - 1).toNat, by rw [mem_irange] at h; lia, by rw [mem_irange] at h; lia⟩

theorem mem_of_nat {a n : ℕ} (h : a < n) : (a : ℤ) + 1 ∈ irange 1 (n : ℤ) :=
  mem_irange.mpr ⟨by lia, by lia⟩

theorem square_iff (A : List (List Int)) (n : ℕ) : specSquare A n ↔ Sq A n := by
  constructor
  · rintro ⟨h1, h2⟩
    have len : A.length = n := by exact_mod_cast h1
    exact ⟨len, fun a ha => by exact_mod_cast h2 _ (mem_of_nat (len ▸ ha))⟩
  · rintro ⟨h1, h2⟩
    refine ⟨by rw [h1], fun i hi => ?_⟩
    obtain ⟨a, rfl, ha⟩ := nat_of_mem hi
    rw [h2 a (by lia)]

theorem sq_map (n : ℕ) (f : ℤ → ℤ → ℤ) :
    Sq ((irange 1 (n : ℤ)).map fun i => (irange 1 (n : ℤ)).map fun j => f i j) n :=
  ⟨length_map_irange_nat _ _, fun a ha => by rw [idx_map_irange_nat _ _ _ ha, length_map_irange_nat]⟩

theorem ent_map (n : ℕ) (f : ℤ → ℤ → ℤ) (a b : ℕ) (ha : a < n) (hb : b < n) :
    ent ((irange 1 (n : ℤ)).map fun i => (irange 1 (n : ℤ)).map fun j => f i j) a b = f (a + 1) (b + 1) := by
  unfold ent; rw [idx_map_irange_nat _ _ _ ha, idx_map_irange_nat _ _ _ hb]

theorem sq_delete (A : List (List Int)) (i j : ℤ) (n : ℕ) : Sq (specDelete A i j ((n : ℤ) + 1)) n := by
  unfold specDelete; rw [show (n : ℤ) + 1 - 1 = n by ring]; exact sq_map n _

theorem sq_transform (U G : List (List Int)) (n : ℕ) : Sq (specTransform U G n) n := sq_map n _

theorem sq_cube (c R : ℤ) (n : ℕ) : Sq (specCube c n R) n := sq_map n _

theorem delete_ok (A : List (List Int)) (i j : ℤ) (n : ℕ) (h : Sq A n) : specDeleteDefined A i j n := by
  intro p hp q hq
  obtain ⟨a, rfl, ha⟩ := nat_of_mem hp
  obtain ⟨b, rfl, hb⟩ := nat_of_mem hq
  have hr : ∃ r : ℕ, r < n ∧ (if (a : ℤ) + 1 < i then (a : ℤ) + 1 else (a : ℤ) + 1 + 1) = (r : ℤ) + 1 := by
    split_ifs
    · exact ⟨a, by lia, rfl⟩
    · exact ⟨a + 1, by lia, by push_cast; ring⟩
  obtain ⟨r, hr1, hr2⟩ := hr
  rw [hr2, h.2 r hr1, h.1]
  refine ⟨⟨by lia, by lia⟩, ?_, ?_⟩ <;> split_ifs <;> lia

theorem det_ok (n : ℕ) (A : List (List Int)) (h : Sq A n) : specDetDefined A n = true := by
  induction n generalizing A with
  | zero => rw [specDetDefined]; simp
  | succ n ih =>
    rw [specDetDefined]
    refine decide_eq_true fun _ j hj => ?_
    obtain ⟨b, rfl, hb⟩ := nat_of_mem hj
    have h0 := h.2 0 (by lia)
    simp only [Nat.cast_zero, zero_add] at h0
    refine ⟨⟨le_refl _, by rw [h.1]; lia⟩, ⟨by lia, by rw [h0]; lia⟩, delete_ok A 1 _ _ h, ?_⟩
    have := ih _ (sq_delete A 1 ((b : ℤ) + 1) n)
    rwa [show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, show ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 by push_cast; ring]

theorem trace_ok (A : List (List Int)) (n : ℕ) (h : Sq A n) : specTraceDefined A n := by
  intro i hi
  obtain ⟨a, rfl, ha⟩ := nat_of_mem hi
  rw [h.2 a (by exact_mod_cast ha), h.1]; lia

theorem adj_trace_ok (A : List (List Int)) (n : ℕ) (h : Sq A n) : specAdjTraceDefined A n := by
  intro j hj
  obtain ⟨b, rfl, hb⟩ := nat_of_mem hj
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  refine ⟨delete_ok A _ _ _ h, ?_⟩
  have := det_ok m _ (sq_delete A ((b : ℤ) + 1) ((b : ℤ) + 1) m)
  rwa [show ((m + 1 : ℕ) : ℤ) - 1 = m by push_cast; ring, show ((m + 1 : ℕ) : ℤ) = (m : ℤ) + 1 by push_cast; ring]

theorem transform_ok (U G : List (List Int)) (n : ℕ) (hU : Sq U n) (hG : Sq G n) : specTransformDefined U G n := by
  intro i hi' k hk' a ha' c hc'
  obtain ⟨i, rfl, hi⟩ := nat_of_mem hi'
  obtain ⟨k, rfl, hk⟩ := nat_of_mem hk'
  obtain ⟨a, rfl, ha⟩ := nat_of_mem ha'
  obtain ⟨c, rfl, hc⟩ := nat_of_mem hc'
  rw [hU.1, hG.1, hU.2 i (by exact_mod_cast hi), hU.2 k (by exact_mod_cast hk), hG.2 a (by exact_mod_cast ha)]
  and_intros <;> lia

theorem cube_ok (c R : ℤ) (n : ℕ) : specCubeDefined c n R := by
  intro i hi j hj
  obtain ⟨i, rfl, hi⟩ := nat_of_mem hi
  obtain ⟨j, rfl, hj⟩ := nat_of_mem hj
  refine ⟨by ring_nf; vjl_arith, pow_ne_zero _ (by lia), by lia⟩

theorem ent_leading (A : List (List Int)) (k a b : ℕ) (ha : a < k) (hb : b < k) :
    ent (specLeading A k) a b = ent A a b := by
  unfold ent specLeading; rw [idx_map_irange_nat _ _ _ ha]
  simp [slice, idx, List.getD_eq_getElem?_getD, hb]

theorem det_leading (A : List (List Int)) (k : ℕ) : specDet (specLeading A k) k = lead (ent A) k := by
  rw [det_eq]; congr 1; ext a b; exact ent_leading A k a b a.isLt b.isLt

theorem det_eq_lead (A : List (List Int)) (n : ℕ) : specDet A n = lead (ent A) n := det_eq n A

def ext0 {n : ℕ} (x : Fin n → ℤ) : ℕ → ℤ := fun k => if h : k < n then x ⟨k, h⟩ else 0

theorem form_eq (A : List (List Int)) (n : ℕ) (x : Fin n → ℤ) :
    x ⬝ᵥ toM A n *ᵥ x = ∑ i ∈ range n, ∑ j ∈ range n, ent A i j * ext0 x i * ext0 x j := by
  have hx : ∀ i : Fin n, ext0 x i = x i := fun i => by simp [ext0, i.isLt]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, ent A i j * ext0 x i * ext0 x j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => ent A i j * ext0 x i * ext0 x j), Matrix.mulVec, dotProduct,
    mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hx, hx]; simp [toM]; ring

structure Gram (A : List (List Int)) (n : ℕ) : Prop where
  sq : Sq A n
  symm : ∀ a b, a < n → b < n → ent A a b = ent A b a
  lead_pos : ∀ m ≤ n, 0 < lead (ent A) m
  transpose : (toM A n)ᵀ = toM A n
  pd : ∀ x : Fin n → ℤ, x ≠ 0 → 0 < x ⬝ᵥ toM A n *ᵥ x
  psd : ∀ x : Fin n → ℤ, 0 ≤ x ⬝ᵥ toM A n *ᵥ x
  det_pos : 0 < specDet A n

theorem gram_of (A : List (List Int)) (n : ℕ) (h : specGramOk A n) : Gram A n := by
  obtain ⟨hsq, hsy, hpd, _⟩ := h
  have hsym : ∀ a b, a < n → b < n → ent A a b = ent A b a := fun a b ha hb =>
    (hsy _ (mem_of_nat ha) _ (mem_of_nat hb)).2.2.2.2
  have hpos : ∀ m ≤ n, 0 < lead (ent A) m := by
    intro m hm
    rcases m with _ | a
    · simp [lead_zero]
    · have := (hpd _ (mem_of_nat (show a < n by lia))).2.2
      rwa [show (a : ℤ) + 1 = ((a + 1 : ℕ) : ℤ) by push_cast; ring, det_leading] at this
  refine ⟨(square_iff A n).mp hsq, hsym, hpos, ?_, fun x hx => ?_, fun x => ?_, ?_⟩
  · ext a b; exact hsym b a b.isLt a.isLt
  · rw [form_eq]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    exact form_pos (ent A) n (ext0 x) hsym hpos ⟨i, i.isLt, by simpa [ext0, i.isLt] using hi⟩
  · rw [form_eq]; exact form_nonneg (ent A) n (ext0 x) hsym hpos
  · rw [det_eq_lead]; exact hpos n le_rfl

theorem row_form (U G : List (List Int)) (n : ℕ) (i : Fin n) :
    ent (specTransform U G n) i i = toM U n i ⬝ᵥ toM G n *ᵥ toM U n i := by
  show toM (specTransform U G n) n i i = _
  rw [toM_transform]
  simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec, sum_mul, mul_sum]
  rw [sum_comm]; exact sum_congr rfl fun a _ => sum_congr rfl fun c _ => by ring

theorem adj_eq (A : List (List Int)) (m : ℕ) (j : Fin (m + 1)) :
    (toM A (m + 1)).adjugate j j = specDet (specDelete A ((j : ℤ) + 1) ((j : ℤ) + 1) ((m : ℤ) + 1)) m := by
  rw [adjugate_fin_succ_eq_det_submatrix, det_eq, toM_delete, ← two_mul, pow_mul]; simp

theorem trace_eq (A : List (List Int)) (n : ℕ) : specTrace A n = ∑ i : Fin n, ent A i i := by
  unfold specTrace; rw [sum_irange]; rfl

theorem adj_trace_eq (A : List (List Int)) (m : ℕ) :
    specAdjTrace A ((m + 1 : ℕ) : ℤ) = ∑ j : Fin (m + 1), (toM A (m + 1)).adjugate j j := by
  unfold specAdjTrace; rw [sum_irange]
  refine sum_congr rfl fun j _ => ?_
  rw [adj_eq]; congr 2; push_cast; ring

theorem box_spec (U GM GL : List (List Int)) (n : ℕ) (hM : Gram GM n) (hU : specTransform U GM n = GL)
    (i j : ℕ) (hi : i < n) (hj : j < n) :
    ent U i j ^ 2 * specDet GM n ≤ specTrace GL n * specAdjTrace GM n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by lia⟩
  have hb := box (toM GM (m + 1)) hM.transpose hM.pd (by rw [← det_eq]; exact hM.det_pos)
    (toM U (m + 1) ⟨i, hi⟩) ⟨j, hj⟩
  have hdiag : ∀ k : Fin (m + 1), ent GL k k = toM U (m + 1) k ⬝ᵥ toM GM (m + 1) *ᵥ toM U (m + 1) k :=
    fun k => by rw [← hU, row_form]
  rw [det_eq, trace_eq, adj_trace_eq]
  have hnn : ∀ k : Fin (m + 1), 0 ≤ ent GL k k := fun k => by rw [hdiag k]; exact hM.psd _
  have h1 : ent GL i i ≤ ∑ k : Fin (m + 1), ent GL k k := by
    have := Finset.single_le_sum (f := fun k : Fin (m + 1) => ent GL k k) (fun k _ => hnn k) (mem_univ ⟨i, hi⟩)
    exact this
  have h2 : (toM GM (m + 1)).adjugate ⟨j, hj⟩ ⟨j, hj⟩ ≤ ∑ k : Fin (m + 1), (toM GM (m + 1)).adjugate k k := by
    have := Finset.single_le_sum (f := fun k : Fin (m + 1) => (toM GM (m + 1)).adjugate k k)
      (fun k _ => (box (toM GM (m + 1)) hM.transpose hM.pd (by rw [← det_eq]; exact hM.det_pos) 0 k).1.le)
      (mem_univ ⟨j, hj⟩)
    exact this
  have h3 := hdiag ⟨i, hi⟩
  have h4 : 0 ≤ ent GL i i := by rw [h3]; exact hM.psd _
  calc ent U i j ^ 2 * (toM GM (m + 1)).det
      ≤ ent GL i i * (toM GM (m + 1)).adjugate ⟨j, hj⟩ ⟨j, hj⟩ := by rw [h3]; exact hb.2
    _ ≤ _ := mul_le_mul h1 h2 hb.1.le (h4.trans h1)

theorem count_le (N : ℕ) (y : ℤ) :
    ∑ k ∈ range N, (if (k : ℤ) + 1 ≤ y then (1 : ℤ) else 0) = min (N : ℤ) (max y 0) := by
  induction N with
  | zero => simp
  | succ N ih => rw [sum_range_succ, ih]; push_cast; split_ifs <;> lia

theorem radius_ge (t D y : ℤ) (hD : 1 ≤ D) (hy : 0 ≤ y) (h : y * y * D ≤ t) :
    y ≤ ((irange 1 t).map fun r => if r * r * D ≤ t then (1 : ℤ) else 0).sum := by
  have ht : 0 ≤ t := le_trans (by vjl_arith) h
  obtain ⟨N, rfl⟩ : ∃ N : ℕ, t = N := ⟨t.toNat, by lia⟩
  rw [sum_irange, Fin.sum_univ_eq_sum_range (fun k : ℕ => if ((k : ℤ) + 1) * ((k : ℤ) + 1) * D ≤ N then (1 : ℤ) else 0)]
  have hyN : y ≤ N := by nlinarith
  calc y = ∑ k ∈ range N, (if (k : ℤ) + 1 ≤ y then (1 : ℤ) else 0) := by rw [count_le]; lia
    _ ≤ _ := sum_le_sum fun k _ => by
      split_ifs with h1 h2 <;> try lia
      exact absurd (le_trans (by have := mul_le_mul h1 h1 (by vjl_arith) hy; vjl_arith) h) h2

theorem radius_nonneg (t D : ℤ) : 0 ≤ ((irange 1 t).map fun r => if r * r * D ≤ t then (1 : ℤ) else 0).sum :=
  List.sum_nonneg fun a ha => by
    obtain ⟨r, _, rfl⟩ := List.mem_map.mp ha
    split_ifs <;> lia

theorem entry_le_radius (U GM GL : List (List Int)) (n : ℕ) (hM : Gram GM n) (hU : specTransform U GM n = GL)
    (i j : ℕ) (hi : i < n) (hj : j < n) : |ent U i j| ≤ specRadius GL GM n := by
  have h := box_spec U GM GL n hM hU i j hi hj
  unfold specRadius
  refine radius_ge _ _ _ hM.det_pos (abs_nonneg _) ?_
  rw [abs_mul_abs_self, ← sq]; exact h

theorem eq_of_ent (A B : List (List Int)) (n : ℕ) (hA : Sq A n) (hB : Sq B n)
    (h : ∀ i j, i < n → j < n → ent A i j = ent B i j) : A = B := by
  refine List.ext_getElem (by rw [hA.1, hB.1]) fun i h1 h2 => ?_
  have hi : i < n := hA.1 ▸ h1
  have e1 := idx_succ_getElem _ h1
  have e2 := idx_succ_getElem _ h2
  have l1 := hA.2 i hi
  have l2 := hB.2 i hi
  rw [e1] at l1; rw [e2] at l2
  refine List.ext_getElem (by rw [l1, l2]) fun j k1 k2 => ?_
  have := h i j hi (l1 ▸ k1)
  unfold ent at this
  rw [e1, e2, idx_succ_getElem _ k1, idx_succ_getElem _ k2] at this
  exact this

theorem cube_exists (U : List (List Int)) (n : ℕ) (R : ℤ) (hR : 0 ≤ R) (hU : Sq U n)
    (hb : ∀ i j, i < n → j < n → |ent U i j| ≤ R) :
    ∃ c ∈ irange 0 ((2 * R + 1) ^ ((n : ℤ) * n).toNat - 1), specCube c n R = U := by
  obtain ⟨B, hB⟩ : ∃ B : ℕ, 2 * R + 1 = B := ⟨(2 * R + 1).toNat, by lia⟩
  set L := List.ofFn (fun p : Fin (n * n) => (ent U (p / n) (p % n) + R).toNat)
  have hL : ∀ d ∈ L, d < B := by
    intro d hd
    obtain ⟨p, rfl⟩ := List.mem_ofFn.mp hd
    have hp := p.isLt
    have hn : 0 < n := by
      rcases Nat.eq_zero_or_pos n with h | h
      · subst h; simp at hp
      · exact h
    have := abs_le.mp (hb (p / n) (p % n) (Nat.div_lt_of_lt_mul hp) (Nat.mod_lt _ hn))
    lia
  refine ⟨((Nat.ofDigits B L : ℕ) : ℤ), mem_irange.mpr ⟨by vjl_arith, ?_⟩, ?_⟩
  · have : Nat.ofDigits B L < B ^ L.length := by
      by_cases regular : 1 < B
      · exact Nat.ofDigits_lt_base_pow_length regular hL
      · have one : B = 1 := by lia
        have zeros := List.eq_replicate_of_mem (l := L) (a := 0) fun d hd => by have := hL d hd; lia
        rw [one, Nat.ofDigits_one, one_pow, zeros]
        simp
    rw [List.length_ofFn] at this
    rw [hB, show ((n : ℤ) * n).toNat = n * n by lia]
    have : ((Nat.ofDigits B L : ℕ) : ℤ) < ((B ^ (n * n) : ℕ) : ℤ) := by exact_mod_cast this
    rw [Nat.cast_pow] at this; lia
  · refine eq_of_ent _ _ n (sq_cube _ _ _) hU fun i j hi hj => ?_
    unfold specCube
    have hp : n * i + j < L.length := by simp only [L, List.length_ofFn]; nlinarith
    rw [ent_map n _ i j hi hj, hB,
      show ((n : ℤ) * ((i : ℤ) + 1 - 1) + ((j : ℤ) + 1) - 1).toNat = n * i + j by
        rw [show (n : ℤ) * ((i : ℤ) + 1 - 1) + ((j : ℤ) + 1) - 1 = ((n * i + j : ℕ) : ℤ) by push_cast; ring]
        exact Int.toNat_natCast _,
      ← Nat.cast_pow, Int.fdiv_eq_ediv_of_nonneg _ (by vjl_arith), ← Int.natCast_ediv,
      Int.fmod_eq_emod_of_nonneg _ (by vjl_arith), ← Int.natCast_emod,
      Nat.ofDigits_div_pow_eq_ofDigits_drop _ (show 0 < B by lia) L hL, Nat.ofDigits_mod_eq_head!,
      List.head!_eq_head?_getD, List.head?_drop, List.getElem?_eq_getElem hp, Option.getD_some,
      Nat.mod_eq_of_lt (hL _ (List.getElem_mem hp)), List.getElem_ofFn]
    have h1 : (n * i + j) / n = i := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ (by lia), Nat.div_eq_of_lt hj, zero_add]
    have h2 : (n * i + j) % n = j := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hj]
    rw [h1, h2]
    have := abs_le.mp (hb i j hi hj)
    lia

theorem box_iff (GL GM : List (List Int)) (n : ℕ) (R : ℤ) (hM : Sq GM n) :
    specIsometryInBox GL GM n R ↔
      ∃ c ∈ irange 0 ((2 * R + 1) ^ ((n : ℤ) * n).toNat - 1), specTransform (specCube c n R) GM n = GL := by
  constructor
  · rintro ⟨_, c, hc, ⟨_, _, h⟩, _⟩; exact ⟨c, hc, h⟩
  · rintro ⟨c, hc, h⟩
    refine ⟨by vjl_arith, ?_⟩
    classical
    have hc0 := (mem_irange.mp hc).1
    have hex : ∃ k : ℕ, specTransform (specCube k n R) GM n = GL := ⟨c.toNat, by rwa [Int.toNat_of_nonneg hc0]⟩
    have hle : Nat.find hex ≤ c.toNat := Nat.find_min' hex (by rwa [Int.toNat_of_nonneg hc0])
    refine ⟨Nat.find hex, mem_irange.mpr ⟨by vjl_arith, by have := (mem_irange.mp hc).2; lia⟩,
      ⟨cube_ok _ _ _, transform_ok _ _ _ (sq_cube _ _ _) hM, Nat.find_spec hex⟩, fun c' hc' hlt => ?_⟩
    refine ⟨cube_ok _ _ _, transform_ok _ _ _ (sq_cube _ _ _) hM, fun h' => ?_⟩
    have h0 := (mem_irange.mp hc').1
    exact Nat.find_min hex (show c'.toNat < Nat.find hex by lia) (by rwa [Int.toNat_of_nonneg h0])

theorem box_f_iff (GL GM : List (List Int)) (n : ℕ) (R : ℤ) (hM : Sq GM n) :
    specIsometryInBoxFalse GL GM n R ↔
      ∀ c ∈ irange 0 ((2 * R + 1) ^ ((n : ℤ) * n).toNat - 1), specTransform (specCube c n R) GM n ≠ GL := by
  constructor
  · rintro ⟨_, h⟩ c hc; exact (h c hc).2.2
  · intro h
    exact ⟨by vjl_arith, fun c hc => ⟨cube_ok _ _ _, transform_ok _ _ _ (sq_cube _ _ _) hM, h c hc⟩⟩

theorem isometric_iff (GL GM : List (List Int)) (n : ℕ) (hn : 0 < n) (hL : Sq GL n) (hM : Gram GM n) :
    specIsometric GL GM n ↔ specDet GL n = specDet GM n ∧ ∃ U, Sq U n ∧ specTransform U GM n = GL := by
  have hR : 0 ≤ specRadius GL GM n := radius_nonneg _ _
  constructor
  · rintro (h | ⟨⟨_, _, hdet⟩, _, hbox⟩)
    · lia
    · obtain ⟨c, _, h⟩ := (box_iff GL GM n _ hM.sq).mp hbox
      exact ⟨hdet, _, sq_cube _ _ _, h⟩
  · rintro ⟨hdet, U, hU, ht⟩
    right
    refine ⟨⟨det_ok n GL hL, det_ok n GM hM.sq, hdet⟩,
      ⟨trace_ok GL n hL, adj_trace_ok GM n hM.sq, det_ok n GM hM.sq⟩, ?_⟩
    obtain ⟨c, hc, hcube⟩ := cube_exists U n _ hR hU fun i j hi hj => entry_le_radius U GM GL n hM ht i j hi hj
    exact (box_iff GL GM n _ hM.sq).mpr ⟨c, hc, by rw [hcube]; exact ht⟩

theorem isometric_f_iff (GL GM : List (List Int)) (n : ℕ) (hL : Sq GL n) (hM : Gram GM n) :
    specIsometricFalse GL GM n ↔ ¬ specIsometric GL GM n := by
  have hR : 0 ≤ specRadius GL GM n := radius_nonneg _ _
  have h1 := det_ok n GL hL
  have h2 := det_ok n GM hM.sq
  have hr : specRadiusDefined GL GM n := ⟨trace_ok GL n hL, adj_trace_ok GM n hM.sq, h2⟩
  unfold specIsometric specIsometricFalse
  rw [box_iff GL GM n _ hM.sq, box_f_iff GL GM n _ hM.sq]
  simp only [h1, h2, true_and, not_or, not_and, not_exists]
  constructor
  · rintro ⟨hn, h | ⟨hdet, _, hall⟩⟩
    · exact ⟨hn, fun e => absurd e h⟩
    · exact ⟨hn, fun _ _ c hc => hall c hc⟩
  · rintro ⟨hn, h⟩
    refine ⟨hn, ?_⟩
    by_cases hdet : specDet GL n = specDet GM n
    · exact Or.inr ⟨hdet, hr, fun c hc => h hdet hr c hc⟩
    · exact Or.inl hdet

end Spec

section Isqrt

theorem isqrt_step (K s : ℤ) (hK : 0 ≤ K) (hs : 0 < s) : K < ((s + K.tdiv s).tdiv 2 + 1) ^ 2 := by
  rw [Int.tdiv_eq_ediv_of_nonneg hK]
  set q := K / s
  have hq : 0 ≤ q := Int.ediv_nonneg hK hs.le
  rw [Int.tdiv_eq_ediv_of_nonneg (by lia)]
  have h1 := Int.lt_ediv_add_one_mul_self K hs
  have h2 : s + q ≤ 2 * ((s + q) / 2) + 1 := by lia
  vjl_arith [sq_nonneg (q + 1 - s)]

theorem isqrt_stop (K s : ℤ) (hK : 0 ≤ K) (hs : 0 < s) (h : s ≤ (s + K.tdiv s).tdiv 2) : s * s ≤ K := by
  rw [Int.tdiv_eq_ediv_of_nonneg hK] at h
  have hq : 0 ≤ K / s := Int.ediv_nonneg hK hs.le
  rw [Int.tdiv_eq_ediv_of_nonneg (by lia)] at h
  have h1 := Int.ediv_mul_le K hs.ne'
  have h2 : s ≤ K / s := by lia
  vjl_arith

theorem isqrt_pos (K s : ℤ) (hK : 1 ≤ K) (hs : 0 < s) : 0 < (s + K.tdiv s).tdiv 2 := by
  have h := isqrt_step K s (by lia) hs
  have hq : 0 ≤ K.tdiv s := by rw [Int.tdiv_eq_ediv_of_nonneg (by lia)]; exact Int.ediv_nonneg (by lia) hs.le
  have h0 : 0 ≤ (s + K.tdiv s).tdiv 2 := by rw [Int.tdiv_eq_ediv_of_nonneg (by lia)]; lia
  by_contra h'
  have : (s + K.tdiv s).tdiv 2 = 0 := by lia
  rw [this] at h; lia

theorem isqrt_eq_sqrt (K s : ℤ) (hs : 0 ≤ s) (h1 : s * s ≤ K) (h2 : K < (s + 1) ^ 2) : s = Int.sqrt K := by
  have hK : 0 ≤ K := le_trans (mul_nonneg hs hs) h1
  obtain ⟨a, rfl⟩ : ∃ a : ℕ, s = a := ⟨s.toNat, by lia⟩
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, K = k := ⟨K.toNat, by lia⟩
  unfold Int.sqrt
  rw [Int.toNat_natCast, ← Nat.eq_sqrt.mpr ⟨by exact_mod_cast h1, by zify; grind⟩]

theorem sqrt_bound (K w r : ℤ) (hr : 0 ≤ r) (hw : w ^ 2 ≤ K) (hK : K < (r + 1) ^ 2) : -r ≤ w ∧ w ≤ r := by
  constructor <;> vjl_arith [sq_nonneg (w + r + 1), sq_nonneg (w - r - 1)]

theorem enum_range (D s r xk K : ℤ) (hD : 0 < D) (hr : 0 ≤ r) (hw : (D * xk + s) ^ 2 ≤ K)
    (hK : K < (r + 1) ^ 2) : -((r + s).fdiv D) ≤ xk ∧ xk ≤ (r - s).fdiv D := by
  obtain ⟨h1, h2⟩ := sqrt_bound K _ r hr hw hK
  rw [Int.fdiv_eq_ediv_of_nonneg _ hD.le, Int.fdiv_eq_ediv_of_nonneg _ hD.le]
  constructor
  · have : -xk ≤ (r + s) / D := (Int.le_ediv_iff_mul_le hD).mpr (by grind)
    lia
  · exact (Int.le_ediv_iff_mul_le hD).mpr (by grind)

theorem range_sound (D s r xk : ℤ) (hD : 0 < D) (h1 : -((r + s).fdiv D) ≤ xk) (h2 : xk ≤ (r - s).fdiv D) :
    -r ≤ D * xk + s ∧ D * xk + s ≤ r := by
  rw [Int.fdiv_eq_ediv_of_nonneg _ hD.le] at h1 h2
  have e1 := Int.ediv_mul_le (r - s) hD.ne'
  have e2 := Int.ediv_mul_le (r + s) hD.ne'
  constructor <;> vjl_arith

end Isqrt

section Leibniz

theorem det_abs_le {s : ℕ} (A : Matrix (Fin s) (Fin s) ℤ) (M : ℤ) (h : ∀ a b, |A a b| ≤ M) :
    |A.det| ≤ (s.factorial : ℤ) * M ^ s := by
  have := Matrix.det_le (abv := AbsoluteValue.abs) h
  simpa [nsmul_eq_mul] using this

theorem lead_abs_le (g : ℕ → ℕ → ℤ) (n : ℕ) (M : ℤ) (hg : ∀ a b, a < n → b < n → |g a b| ≤ M)
    (m : ℕ) (hm : m ≤ n) : |lead g m| ≤ (m.factorial : ℤ) * M ^ m :=
  det_abs_le _ M fun a b => hg a b (by lia) (by lia)

theorem bord_abs_le (g : ℕ → ℕ → ℤ) (n : ℕ) (M : ℤ) (hg : ∀ a b, a < n → b < n → |g a b| ≤ M)
    (m i j : ℕ) (hm : m < n) (hi : i < n) (hj : j < n) :
    |bord g m i j| ≤ ((m + 1).factorial : ℤ) * M ^ (m + 1) :=
  det_abs_le _ M fun a b => by
    have ha := a.isLt; have hb := b.isLt
    apply hg <;> simp only [bsel] <;> split_ifs <;> lia

theorem fact_mono (M : ℤ) (hM : 1 ≤ M) (k n : ℕ) (h : k ≤ n) :
    (k.factorial : ℤ) * M ^ k ≤ (n.factorial : ℤ) * M ^ n := by
  have h1 : (k.factorial : ℤ) ≤ n.factorial := by exact_mod_cast Nat.factorial_le h
  have h2 : M ^ k ≤ M ^ n := pow_le_pow_right₀ hM h
  exact mul_le_mul h1 h2 (by vjl_arith) (by vjl_arith)

theorem fact_eq (n : ℕ) : specFact n = n.factorial := by
  induction n with
  | zero => rw [specFact]; simp
  | succ n ih =>
    rw [specFact, ite_eq_right (by lia), show ((n + 1 : ℕ) : ℤ) - 1 = n by push_cast; ring, ih]
    push_cast [Nat.factorial_succ]; ring

theorem small_max (A : List (List Int)) (n : ℕ) (h : specSmall A n) :
    ∃ M : ℤ, 0 ≤ M ∧ (∀ a b, a < n → b < n → |ent A a b| ≤ M) ∧
      2 * (n.factorial : ℤ) ^ 2 * M ^ (2 * n + 1) ≤ IntTy.i64.max := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, fun a b ha => absurd ha (Nat.not_lt_zero _), by decide⟩
  obtain ⟨⟨a0, b0⟩, -, hmax⟩ := Finset.exists_max_image (univ : Finset (Fin n × Fin n))
    (fun p => |ent A p.1 p.2|) ⟨(⟨0, hn⟩, ⟨0, hn⟩), mem_univ _⟩
  refine ⟨|ent A a0 b0|, abs_nonneg _, fun a b ha hb => hmax (⟨a, ha⟩, ⟨b, hb⟩) (mem_univ _), ?_⟩
  have := (h _ (mem_of_nat a0.isLt) _ (mem_of_nat b0.isLt)).2.2
  rw [fact_eq, show ((2 : ℤ) * n + 1).toNat = 2 * n + 1 by lia] at this
  have habs : (if A⟦(a0 : ℤ) + 1⟧⟦(b0 : ℤ) + 1⟧ < 0 then -A⟦(a0 : ℤ) + 1⟧⟦(b0 : ℤ) + 1⟧
      else A⟦(a0 : ℤ) + 1⟧⟦(b0 : ℤ) + 1⟧) = |ent A a0 b0| := by
    unfold ent; split_ifs with hc
    · exact (abs_of_neg hc).symm
    · exact (abs_of_nonneg (not_lt.mp hc)).symm
  rw [habs] at this
  exact this

end Leibniz

end IsoMath

end

set_option autoImplicit false

noncomputable section

namespace IsoMath

open Matrix Finset

section FieldForm

variable {K : Type*} [Field K] (g : ℕ → ℕ → K) (n : ℕ) (x : ℕ → K)

def TF (m : ℕ) : K := ∑ i ∈ Ico m n, ∑ j ∈ Ico m n, bord g m i j * x i * x j

def WF (m : ℕ) : K := ∑ j ∈ Ico m n, bord g m m j * x j

theorem WF_split (m : ℕ) (hm : m < n) :
    WF g n x m = lead g (m + 1) * x m + ∑ j ∈ Ico (m + 1) n, bord g m m j * x j := by
  rw [WF, Finset.sum_eq_sum_Ico_succ_bot hm, lead_succ]

theorem TF_succ (hg : ∀ a b, a < n → b < n → g a b = g b a) (m : ℕ) (hm : m < n) (hl : lead g m ≠ 0) :
    lead g (m + 1) * TF g n x m = WF g n x m ^ 2 + lead g m * TF g n x (m + 1) := by
  set s := ∑ j ∈ Ico (m + 1) n, bord g m m j * x j
  have hs : ∀ i ∈ Ico (m + 1) n, bord g m i m = bord g m m i := fun i hi =>
    bord_symm g n m i m hg hm.le (by simp at hi; lia) hm
  have hT : TF g n x m = bord g m m m * x m * x m + 2 * x m * s +
      ∑ i ∈ Ico (m + 1) n, ∑ j ∈ Ico (m + 1) n, bord g m i j * x i * x j := by
    unfold TF
    rw [sum_eq_sum_Ico_succ_bot hm, sum_eq_sum_Ico_succ_bot hm]
    simp_rw [sum_eq_sum_Ico_succ_bot hm]
    rw [sum_add_distrib]
    have e1 : ∑ j ∈ Ico (m + 1) n, bord g m m j * x m * x j = x m * s := by
      rw [mul_sum]; exact sum_congr rfl fun j _ => by ring
    have e2 : ∑ i ∈ Ico (m + 1) n, bord g m i m * x i * x m = x m * s := by
      rw [mul_sum]; exact sum_congr rfl fun j hj => by rw [hs j hj]; ring
    rw [e1, e2]; ring
  have hT1 : lead g m * TF g n x (m + 1) =
      bord g m m m * ∑ i ∈ Ico (m + 1) n, ∑ j ∈ Ico (m + 1) n, bord g m i j * x i * x j - s * s := by
    unfold TF
    rw [mul_sum, mul_sum, sum_mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rw [mul_sum, mul_sum, ← sum_sub_distrib]
    refine sum_congr rfl fun j _ => ?_
    have := sylvester_field g m i j hl
    rw [hs i hi] at this
    linear_combination x i * x j * this
  rw [hT, WF_split g n x m hm, lead_succ]
  linear_combination (-1 : K) * hT1

theorem TF_congr (y : ℕ → K) (m : ℕ) (h : ∀ j, m ≤ j → j < n → x j = y j) : TF g n x m = TF g n y m := by
  unfold TF
  exact sum_congr rfl fun i hi => sum_congr rfl fun j hj => by
    simp only [mem_Ico] at hi hj; rw [h i hi.1 hi.2, h j hj.1 hj.2]

theorem TF_smul (c : K) (m : ℕ) : TF g n (fun k => c * x k) m = c ^ 2 * TF g n x m := by
  unfold TF
  rw [mul_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [mul_sum]
  exact sum_congr rfl fun j _ => by ring

end FieldForm

theorem cast_T (g : ℕ → ℕ → ℤ) (n : ℕ) (x : ℕ → ℤ) (m : ℕ) :
    ((T g n x m : ℤ) : ℚ) = TF (castG g) n (fun k => (x k : ℚ)) m := by
  unfold T TF
  push_cast
  simp_rw [cast_bord]

theorem exists_reduce (g : ℕ → ℕ → ℤ) (n : ℕ) (hg : ∀ a b, a < n → b < n → g a b = g b a)
    (hpos : ∀ m ≤ n, 0 < lead g m) (x : ℕ → ℚ) (m : ℕ) (hm : m ≤ n) :
    ∀ d i, i + d = m → ∃ z : ℕ → ℚ, (∀ t, m ≤ t → z t = x t) ∧
      TF (castG g) n z i * lead (castG g) m = lead (castG g) i * TF (castG g) n z m := by
  have hg' : ∀ a b, a < n → b < n → castG g a b = castG g b a := fun a b ha hb => by
    simp [castG, hg a b ha hb]
  have hl : ∀ k ≤ n, lead (castG g) k ≠ 0 := fun k hk => by
    rw [← cast_lead]; exact_mod_cast (hpos k hk).ne'
  intro d
  induction d with
  | zero => intro i hi; subst hi; exact ⟨x, fun _ _ => rfl, mul_comm _ _⟩
  | succ d ih =>
    intro i hi
    obtain ⟨z, hz, hzT⟩ := ih (i + 1) (by lia)
    set v : ℚ := -(∑ t ∈ Ico (i + 1) n, bord (castG g) i i t * z t) / lead (castG g) (i + 1)
    have hL1 := hl (i + 1) (by lia)
    have hne : ∀ t, i + 1 ≤ t → Function.update z i v t = z t := fun t ht =>
      Function.update_of_ne (by lia) _ _
    refine ⟨Function.update z i v, fun t ht => (hne t (by lia)).trans (hz t ht), ?_⟩
    have hW : WF (castG g) n (Function.update z i v) i = 0 := by
      rw [WF_split _ _ _ i (by lia), Function.update_self,
        sum_congr rfl fun t ht => by rw [hne t (mem_Ico.mp ht).1]]
      simp only [v]
      field_simp
      ring
    have e1 := TF_succ (castG g) n (Function.update z i v) hg' i (by lia) (hl i (by lia))
    rw [hW, TF_congr _ _ _ z (i + 1) fun t ht _ => hne t ht] at e1
    rw [TF_congr _ _ (Function.update z i v) z m fun t ht _ => hne t (by lia)]
    refine mul_left_cancel₀ hL1 ?_
    linear_combination lead (castG g) m * e1 + lead (castG g) i * hzT

theorem exists_clear (z : ℕ → ℚ) (n : ℕ) : ∃ L : ℕ, 0 < L ∧ ∃ y : ℕ → ℤ, ∀ i < n, (y i : ℚ) = L * z i := by
  refine ⟨∏ i ∈ range n, (z i).den, prod_pos fun i _ => (z i).den_pos, ?_⟩
  have : ∀ i, ∃ k : ℤ, i < n → (k : ℚ) = ((∏ i ∈ range n, (z i).den : ℕ) : ℚ) * z i := by
    intro i
    by_cases hi : i < n
    · obtain ⟨c, hc⟩ := dvd_prod_of_mem (fun i => (z i).den) (mem_range.mpr hi)
      refine ⟨c * (z i).num, fun _ => ?_⟩
      rw [hc]
      push_cast
      rw [← Rat.mul_den_eq_num]
      ring
    · exact ⟨0, fun h => absurd h hi⟩
  choose y hy using this
  exact ⟨y, fun i hi => hy i hi⟩

theorem form_of (g : ℕ → ℕ → ℤ) (n : ℕ) (v : Fin n → ℤ) :
    v ⬝ᵥ (Matrix.of fun a b : Fin n => g a b) *ᵥ v =
      ∑ i ∈ range n, ∑ j ∈ range n, g i j * ext0 v i * ext0 v j := by
  have hx : ∀ i : Fin n, ext0 v i = v i := fun i => by simp [ext0, i.isLt]
  rw [← Fin.sum_univ_eq_sum_range (fun i => ∑ j ∈ range n, g i j * ext0 v i * ext0 v j)]
  refine sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range (fun j => g i j * ext0 v i * ext0 v j), Matrix.mulVec, dotProduct,
    mul_sum]
  refine sum_congr rfl fun j _ => ?_
  rw [hx, hx]; simp; ring

theorem gram_box (g : ℕ → ℕ → ℤ) (n : ℕ) (hg : ∀ a b, a < n → b < n → g a b = g b a)
    (hpos : ∀ m ≤ n, 0 < lead g m) (v : Fin n → ℤ) (j : Fin n) :
    0 < (Matrix.of fun a b : Fin n => g a b).adjugate j j ∧
      v j ^ 2 * lead g n ≤ T g n (ext0 v) 0 * (Matrix.of fun a b : Fin n => g a b).adjugate j j := by
  have hs : (Matrix.of fun a b : Fin n => g a b)ᵀ = Matrix.of fun a b : Fin n => g a b := by
    ext a b; exact hg b a b.isLt a.isLt
  have hpd : ∀ w : Fin n → ℤ, w ≠ 0 → 0 < w ⬝ᵥ (Matrix.of fun a b : Fin n => g a b) *ᵥ w := fun w hw => by
    rw [form_of]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hw
    exact form_pos g n (ext0 w) hg hpos ⟨i, i.isLt, by simpa [ext0, i.isLt] using hi⟩
  have hb := box _ hs hpd (hpos n le_rfl) v j
  rw [form_of, ← T_zero] at hb
  exact hb

theorem partial_box (g : ℕ → ℕ → ℤ) (n : ℕ) (hg : ∀ a b, a < n → b < n → g a b = g b a)
    (hpos : ∀ m ≤ n, 0 < lead g m) (x : ℕ → ℤ) (m j : ℕ) (hmj : m ≤ j) (hj : j < n) :
    x j ^ 2 * lead g n * lead g m ≤
      T g n x m * (Matrix.of fun a b : Fin n => g a b).adjugate ⟨j, hj⟩ ⟨j, hj⟩ := by
  obtain ⟨z, hz, hzT⟩ :=
    exists_reduce g n hg hpos (fun k => (x k : ℚ)) m (by lia) m 0 (by lia)
  obtain ⟨L, hL, y, hy⟩ := exists_clear z n
  have hb := (gram_box g n hg hpos (fun a => y a) ⟨j, hj⟩).2
  set a := (Matrix.of fun a b : Fin n => g a b).adjugate ⟨j, hj⟩ ⟨j, hj⟩
  have hTy : ((T g n (ext0 fun a : Fin n => y a) 0 : ℤ) : ℚ) = (L : ℚ) ^ 2 * TF (castG g) n z 0 := by
    rw [cast_T, ← TF_smul]
    exact TF_congr _ _ _ _ 0 fun k _ hk => by simp [ext0, hk, hy k hk]
  have hTm : TF (castG g) n z m = ((T g n x m : ℤ) : ℚ) := by
    rw [cast_T]; exact TF_congr _ _ _ _ m fun k hk _ => hz k hk
  have hyj : (y j : ℚ) = L * x j := by rw [hy j hj, hz j hmj]
  have hb' : ((y j : ℤ) : ℚ) ^ 2 * ((lead g n : ℤ) : ℚ) ≤ ((T g n (ext0 fun a : Fin n => y a) 0 : ℤ) : ℚ) * a := by
    exact_mod_cast hb
  rw [hyj, hTy] at hb'
  rw [lead_zero, one_mul, hTm, ← cast_lead] at hzT
  have hL2 : (0 : ℚ) < (L : ℚ) ^ 2 := by positivity
  have h1 : (x j : ℚ) ^ 2 * ((lead g n : ℤ) : ℚ) ≤ TF (castG g) n z 0 * a :=
    le_of_mul_le_mul_left (by linarith) hL2
  have hm0 : (0 : ℚ) < ((lead g m : ℤ) : ℚ) := by exact_mod_cast hpos m (by lia)
  have h2 := mul_le_mul_of_nonneg_right h1 hm0.le
  have h3 : ((x j ^ 2 * lead g n * lead g m : ℤ) : ℚ) ≤ ((T g n x m * a : ℤ) : ℚ) := by
    push_cast
    rw [← hzT]
    linarith
  exact_mod_cast h3

theorem adj_diag_le (g : ℕ → ℕ → ℤ) (n : ℕ) (M : ℤ)
    (hb : ∀ a b, a < n → b < n → |g a b| ≤ M) (j : ℕ) (hj : j < n) :
    (Matrix.of fun a b : Fin n => g a b).adjugate ⟨j, hj⟩ ⟨j, hj⟩ ≤ ((n - 1).factorial : ℤ) * M ^ (n - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by lia⟩
  rw [adjugate_fin_succ_eq_det_submatrix, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul,
    Nat.add_sub_cancel]
  exact (le_abs_self _).trans (det_abs_le _ M fun a b => hb _ _ (Fin.is_lt _) (Fin.is_lt _))

theorem coord_sq_le (g : ℕ → ℕ → ℤ) (n : ℕ) (hg : ∀ a b, a < n → b < n → g a b = g b a)
    (hpos : ∀ m ≤ n, 0 < lead g m) (M : ℤ) (hb : ∀ a b, a < n → b < n → |g a b| ≤ M)
    (x : ℕ → ℤ) (b : ℤ) (hb0 : 0 ≤ b) (m j : ℕ) (hmj : m ≤ j) (hj : j < n)
    (hT : T g n x m ≤ lead g m * b) :
    x j ^ 2 ≤ b * (((n - 1).factorial : ℤ) * M ^ (n - 1)) := by
  have h1 := partial_box g n hg hpos x m j hmj hj
  have h2 := adj_diag_le g n M hb j hj
  have ha := (gram_box g n hg hpos 0 ⟨j, hj⟩).1
  set a := (Matrix.of fun a b : Fin n => g a b).adjugate ⟨j, hj⟩ ⟨j, hj⟩
  have hn := hpos n le_rfl
  have hm := hpos m (by lia)
  have h3 : x j ^ 2 * lead g n ≤ b * a := by
    refine le_of_mul_le_mul_right ?_ hm
    vjl_arith [mul_le_mul_of_nonneg_right hT ha.le]
  vjl_arith [sq_nonneg (x j), mul_le_mul_of_nonneg_left h2 hb0]

theorem T_le_lead (g : ℕ → ℕ → ℤ) (n : ℕ) (hg : ∀ a b, a < n → b < n → g a b = g b a)
    (hpos : ∀ m ≤ n, 0 < lead g m) (x : ℕ → ℤ) (b : ℤ) (m k : ℕ) (hmk : m ≤ k) (hk : k ≤ n)
    (hT : T g n x m ≤ lead g m * b) : T g n x k ≤ lead g k * b := by
  induction k, hmk using Nat.le_induction with
  | base => exact hT
  | succ k hmk ih =>
    have e := T_succ g n x hg k (by lia) (hpos k (by lia)).ne'
    have hL0 := hpos k (by lia)
    have hL1 := hpos (k + 1) hk
    have h := mul_le_mul_of_nonneg_left (ih (by lia)) hL1.le
    refine le_of_mul_le_mul_left ?_ hL0
    vjl_arith [sq_nonneg (W g n x k)]

end IsoMath

end
