/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gamma64.UnitBound
import Numerical.RelativeError

namespace GammaUnit

open Real

def product (start step : Int) : Nat → Int
  | 0 => 1
  | n+1 => product start step n * (start + step*n)

def reducedRatio (k p q : Int) : Int × Int :=
  let a := unitKernel p q
  if 0 < k then
    let n := (k-1).toNat
    (a * product (q+p) q n, scale*q^n)
  else
    let n := (-k).toNat
    (((-1)^n * a)*q^(n+1), (scale*p)*product (q-p) q n)

private noncomputable def risingProduct (a : ℝ) : ℕ → ℝ
  | 0 => 1
  | n+1 => risingProduct a n * (a+n)

private theorem rising_positive {a : ℝ} (ha : 0 < a) (n : ℕ) : 0 < risingProduct a n := by
  induction n with
  | zero => norm_num [risingProduct]
  | succ n ih => exact mul_pos ih (by positivity)

private theorem scaled_product (a d : Int) (hd : 0 < d) (n : ℕ) :
    (product a d n : ℝ) = (d : ℝ)^n * risingProduct (fraction a d) n := by
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  induction n with
  | zero => simp [product, risingProduct]
  | succ n ih =>
    rw [product, Int.cast_mul, ih, pow_succ, risingProduct]
    push_cast
    unfold fraction
    field_simp [d0.ne']

private theorem gamma_up {s : ℝ} (hs : 0 < s) (n : ℕ) :
    Gamma (s + n) = risingProduct s n * Gamma s := by
  induction n with
  | zero => simp [risingProduct]
  | succ n ih =>
    rw [Nat.cast_succ, ← add_assoc, Real.Gamma_add_one (by positivity : s+n ≠ 0), ih, risingProduct]
    ring

private theorem gamma_down {t : ℝ} (ht : 0 < t) (ht' : t < 1) (n : ℕ) :
    Gamma (t - n) * (t * risingProduct (1-t) n) = (-1)^n * Gamma (1+t) := by
  induction n with
  | zero => rw [add_comm 1, Real.Gamma_add_one ht.ne']; simp [risingProduct, mul_comm]
  | succ n ih =>
    have shift : t - (n+1 : ℝ) + 1 = t-n := by ring
    have nz : t - ((n:ℝ)+1) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have recur := Real.Gamma_add_one nz
    rw [shift] at recur
    rw [Nat.cast_succ, risingProduct, pow_succ]
    calc Gamma (t - (n+1)) * (t * (risingProduct (1-t) n * (1-t+n))) = -(Gamma (t-n) * (t*risingProduct (1-t) n)) := by rw [recur]; ring
      _ = _ := by rw [ih]; ring

private noncomputable def coefficient (k : Int) (t : ℝ) : ℝ :=
  if 0 < k then risingProduct (1+t) (k-1).toNat
  else (-1)^(-k).toNat / (t * risingProduct (1-t) (-k).toNat)

private theorem gamma_recurrence {k : Int} {t : ℝ} (lo : 0 ≤ t) (hi : t < 1) (pole : 0 < k ∨ 0 < t) :
    Gamma ((k : ℝ)+t) = coefficient k t * Gamma (1+t) := by
  by_cases hk : 0 < k
  · have index : (((k-1).toNat : ℕ) : ℝ) = k-1 := by exact_mod_cast Int.toNat_of_nonneg (by lia : 0 ≤ k-1)
    have eqn := gamma_up (s := 1+t) (by linarith) (k-1).toNat
    rw [index, show 1+t+(k-1) = (k:ℝ)+t by ring] at eqn
    simpa [coefficient, hk] using eqn
  · have t0 := pole.resolve_left hk
    have index : (((-k).toNat : ℕ) : ℝ) = -(k:ℝ) := by exact_mod_cast Int.toNat_of_nonneg (by lia : 0 ≤ -k)
    have eqn := gamma_down t0 hi (-k).toNat
    rw [index, show t- -(k:ℝ) = k+t by ring] at eqn
    rw [coefficient, ite_eq_right hk, div_mul_eq_mul_div]
    exact (eq_div_iff (mul_pos t0 (rising_positive (by linarith) _)).ne').mpr eqn

private theorem ratio_exact {k p q : Int} (hp : 0 ≤ p) (hpq : p < q) (pole : 0 < k ∨ 0 < p) :
    let r := reducedRatio k p q
    0 < r.2 ∧ fraction r.1 r.2 = coefficient k (fraction p q) * decoded (unitKernel p q) := by
  let t := fraction p q
  have hq : 0 < q := by lia
  have qpos : (0 : ℝ) < q := by exact_mod_cast hq
  have tpos : 0 ≤ t := div_nonneg (by exact_mod_cast hp) qpos.le
  have thi : t < 1 := (div_lt_one qpos).mpr (by exact_mod_cast hpq)
  by_cases hk : 0 < k
  · let n := (k-1).toNat
    have a : fraction (q+p) q = 1+t := by dsimp [t, fraction]; push_cast; field_simp [qpos.ne']
    have h := scaled_product (q+p) q hq n
    rw [a] at h
    simp only [reducedRatio, coefficient, ite_eq_left hk]
    refine ⟨by positivity, ?_⟩
    change fraction (unitKernel p q * product (q + p) q n) (scale * q ^ n) = risingProduct (1+t) n * decoded (unitKernel p q)
    unfold fraction decoded
    push_cast
    rw [h]; field_simp [qpos.ne']
  · let n := (-k).toNat
    have ppos := pole.resolve_left hk
    have t0 : 0 < t := div_pos (by exact_mod_cast ppos) qpos
    have r0 := rising_positive (a := 1-t) (by linarith) n
    have a : fraction (q-p) q = 1-t := by dsimp [t, fraction]; push_cast; field_simp [qpos.ne']
    have h := scaled_product (q-p) q hq n
    rw [a] at h
    have prod0 : (0 : ℝ) < product (q-p) q n := h ▸ mul_pos (pow_pos qpos _) r0
    have prodZ : 0 < product (q-p) q n := by exact_mod_cast prod0
    simp only [reducedRatio, coefficient, ite_eq_right hk]
    refine ⟨mul_pos (mul_pos (by decide : 0 < scale) ppos) prodZ, ?_⟩
    change fraction (((-1)^n * unitKernel p q)*q^(n+1)) ((scale*p)*product (q-p) q n) = (-1)^n/(t*risingProduct (1-t) n)*decoded (unitKernel p q)
    unfold fraction decoded
    push_cast
    rw [h, pow_succ]
    have tEq : t*(q:ℝ) = p := by dsimp [t, fraction]; field_simp
    have pp : (0 : ℝ) < p := by exact_mod_cast ppos
    field_simp [qpos.ne', t0.ne', r0.ne', pp.ne']
    rw [← tEq]
    ring

theorem reduced_accuracy {k p q : Int} (hp : 0 ≤ p) (hpq : p < q) (pole : 0 < k ∨ 0 < p) :
    let r := reducedRatio k p q
    let x := (k : ℝ) + fraction p q
    0 < r.2 ∧ Numerical.RelativeError (1/2^54) (Gamma x) (fraction r.1 r.2) := by
  let t := fraction p q
  have hq : 0 < q := by lia
  have qpos : (0 : ℝ) < q := by exact_mod_cast hq
  have lo : 0 ≤ t := div_nonneg (by exact_mod_cast hp) qpos.le
  have hi : t < 1 := (div_lt_one qpos).mpr (by exact_mod_cast hpq)
  have nonpole : 0 < k ∨ 0 < t := pole.imp_right fun h => div_pos (by exact_mod_cast h) qpos
  have gamma := gamma_recurrence lo hi nonpole
  have half := half_le_gamma (s := 1+t) (by linarith) (by linarith)
  have unit := kernel_error hp hpq.le hq
  have rel : Numerical.RelativeError (1/2^54) (Gamma (1+t)) (decoded (unitKernel p q)) := by
    rw [Numerical.RelativeError, abs_of_nonneg (by linarith : 0 ≤ Gamma (1+t))]
    exact unit.trans (by linarith)
  obtain ⟨den, approx⟩ := ratio_exact hp hpq pole
  refine ⟨den, ?_⟩
  change Numerical.RelativeError _ (Gamma ((k:ℝ)+t)) (fraction _ _)
  rw [gamma, approx]
  exact rel.scale _

theorem reduced_nonpole {k p q : Int} (hp : 0 ≤ p) (hpq : p < q) (pole : 0 < k ∨ 0 < p) :
    ∀ n : ℕ, (k : ℝ) + fraction p q ≠ -(n : ℝ) := by
  have qpos : (0 : ℝ) < q := by exact_mod_cast (show 0 < q by lia)
  have t0 : 0 ≤ fraction p q := div_nonneg (by exact_mod_cast hp) qpos.le
  have t1 : fraction p q < 1 := (div_lt_one qpos).mpr (by exact_mod_cast hpq)
  intro n eqn
  rcases pole with hk | hp'
  · have h : (0 : ℝ) < k := by exact_mod_cast hk
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · have t : 0 < fraction p q := div_pos (by exact_mod_cast hp') qpos
    have cast : (((-(n : Int) - k : Int) : ℝ)) = fraction p q := by push_cast; linarith
    have lo : (0 : Int) < -n-k := by exact_mod_cast (t.trans_eq cast.symm)
    have hi : -(n:Int)-k < 1 := by exact_mod_cast (cast.trans_lt t1)
    lia

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 4096 in
theorem positive_cutoff {x : ℝ} (hx : 172 ≤ x) : 2^1024 < Gamma x := by
  have mono := Real.Gamma_strictMonoOn_Ici.monotoneOn (by norm_num : (172:ℝ) ∈ Set.Ici 2)
    (show x ∈ Set.Ici 2 by change 2 ≤ x; linarith) hx
  have fact : Gamma (172 : ℝ) = Nat.factorial 171 := by convert Real.Gamma_nat_eq_factorial 171 using 2; norm_num
  rw [fact] at mono
  exact lt_of_lt_of_le (by exact_mod_cast (by decide +kernel : (2:ℕ)^1024 < Nat.factorial 171)) mono

private theorem rising_factorial {a : ℝ} (ha : 0 < a) (n : ℕ) :
    a * n.factorial ≤ risingProduct a (n+1) := by
  induction n with
  | zero => simp [risingProduct]
  | succ n ih =>
    rw [risingProduct, Nat.factorial_succ]
    push_cast
    calc a * ((n+1)*n.factorial) = (a*n.factorial)*(n+1) := by ring
      _ ≤ risingProduct a (n+1) * (a + (n+1)) := mul_le_mul ih (by linarith) (by positivity) (rising_positive ha _).le

set_option maxRecDepth 16384 in
set_option exponentiation.threshold 4096 in
theorem negative_cutoff {t : ℝ} (lo : 1/2^1074 ≤ t) (hi : 1/2^1074 ≤ 1-t) {m : ℕ} (hm : 512 ≤ m) :
    |Gamma (t-m)| ≤ 1/2^1075 ∧ (Gamma (t-m) < 0 ↔ Odd m) := by
  have t0 : 0 < t := lt_of_lt_of_le (by positivity) lo
  have a0 : 0 < 1-t := lt_of_lt_of_le (by positivity) hi
  have r0 := rising_positive a0 m
  have d0 := mul_pos t0 r0
  have g0 := Gamma_pos_of_pos (show 0 < 1+t by linarith)
  have relation := gamma_down t0 (by linarith) m
  have magnitude := congrArg abs relation
  simp only [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_pos t0, abs_of_pos r0, abs_of_pos g0] at magnitude
  have f511 : (2:ℝ)^3223 ≤ (Nat.factorial (m-1) : ℝ) := by
    exact_mod_cast (show (2:ℕ)^3223 ≤ Nat.factorial (m-1) from (by decide +kernel : (2:ℕ)^3223 ≤ Nat.factorial 511).trans (Nat.factorial_le (by lia)))
  have factors := rising_factorial a0 (m-1)
  rw [show (m-1)+1 = m by lia] at factors
  have large : (2:ℝ)^1075 ≤ t * risingProduct (1-t) m := by
    calc (2:ℝ)^1075 = (1/2^1074)*(1/2^1074)*2^3223 := by norm_num
      _ ≤ (t*(1-t))*(Nat.factorial (m-1) : ℝ) := mul_le_mul (mul_le_mul lo hi (by positivity) t0.le) f511 (by positivity) (by positivity)
      _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left factors t0.le
  constructor
  · apply (le_div_iff₀ (by positivity : 0 < (2:ℝ)^1075)).mpr
    exact (mul_le_mul_of_nonneg_left large (abs_nonneg _)).trans (magnitude.le.trans (gamma_le_one (by linarith) (by linarith)))
  · by_cases even : Even m
    · rw [even.neg_one_pow, one_mul] at relation
      have pos : 0 < Gamma (t-m) := (mul_pos_iff_of_pos_right d0).mp (relation.trans_gt g0)
      simp [not_lt.mpr pos.le, Nat.not_odd_iff_even.mpr even]
    · have odd := Nat.not_even_iff_odd.mp even
      rw [odd.neg_one_pow, neg_one_mul] at relation
      have neg : Gamma (t-m) < 0 := neg_of_mul_neg_left (relation.trans_lt (neg_neg_of_pos g0)) d0.le
      simp [neg, odd]

end GammaUnit
