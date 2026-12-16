/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Mathlib.Analysis.SpecialFunctions.Log.Basic

open Finset

namespace FrequencyNormalisation

namespace Window

variable {ι : Type*} [Fintype ι]

def lower (budget bins total count : ℤ) : ℤ :=
  max 1 ((count * (budget - bins + 2) - 1) / total)

theorem lower_as_ceiling (budget bins total count : ℤ) (hT : 0 < total) :
    lower budget bins total count = max 1 (-(-(count * (budget-bins+2)) / total)-1) := by
  let n := count * (budget-bins+2)
  change max 1 ((n-1)/total) = max 1 (-(-n/total)-1)
  congr 1
  by_cases hn : 0 < n
  · have h := Int.ediv_of_neg_of_pos (a := -n) (by lia) hT
    change -n / total = _ at h
    simp only [neg_neg] at h
    rw [h]
    ring
  · have h := Int.ediv_of_neg_of_pos (a := n-1) (by lia) hT
    change (n-1) / total = _ at h
    rw [show -(n-1)-1 = -n by lia] at h
    rw [h]
    ring

def upper (budget bins total count : ℤ) : ℤ :=
  min (budget - bins + 1) (count * (budget + bins - 2) / total + 1)

noncomputable def loss (count frequency : ℤ) : ℝ :=
  count * (Real.log frequency - Real.log ((frequency : ℝ) - 1))

noncomputable def score (c m : ι → ℤ) : ℝ :=
  ∑ i, (c i : ℝ) * Real.log (m i)

def Feasible (budget : ℤ) (m : ι → ℤ) : Prop :=
  (∀ i, 0 < m i) ∧ ∑ i, m i = budget

theorem loss_bounds {c k : ℤ} (hc : 0 ≤ c) (hk : 1 < k) :
    (c : ℝ) / k ≤ loss c k ∧ loss c k ≤ (c : ℝ) / (k - 1) := by
  have k1 : (1 : ℝ) < k := by exact_mod_cast hk
  have kp : (0 : ℝ) < k := by linarith
  have sp : 0 < (k : ℝ) - 1 := by linarith
  have cp : (0 : ℝ) ≤ c := by exact_mod_cast hc
  have hi := Real.log_le_sub_one_of_pos (div_pos kp sp)
  have lo := Real.log_le_sub_one_of_pos (div_pos sp kp)
  rw [Real.log_div kp.ne' sp.ne'] at hi
  rw [Real.log_div sp.ne' kp.ne'] at lo
  have one : 1 / (k : ℝ) = 1 - (k - 1) / k := by field_simp; ring
  have other : (k : ℝ) / (k - 1) - 1 = 1 / (k - 1) := by field_simp; ring
  rw [other] at hi
  have lo' : 1 / (k : ℝ) ≤ Real.log k - Real.log ((k : ℝ) - 1) := by linarith
  simpa [loss, div_eq_mul_inv] using
    And.intro (mul_le_mul_of_nonneg_left lo' cp) (mul_le_mul_of_nonneg_left hi cp)

omit [Fintype ι] in
theorem pairwise {c m : ι → ℤ} (hc : ∀ i, 0 < c i) (hm : ∀ i, 0 < m i)
    (balanced : ∀ i j, i ≠ j → 1 < m j → loss (c i) (m i + 1) ≤ loss (c j) (m j))
    (i j : ι) : (m j - 1) * c i ≤ (m i + 1) * c j := by
  by_cases same : i = j
  · subst j
    exact mul_le_mul_of_nonneg_right (by lia) (hc i).le
  by_cases hj : 1 < m j
  · have ri : 0 < (m i + 1 : ℤ) := by have := hm i; lia
    have rj : 0 < m j - 1 := by lia
    have lo := (loss_bounds (hc i).le (show 1 < m i + 1 by have := hm i; lia)).1
    have hi := (loss_bounds (hc j).le hj).2
    have h := lo.trans ((balanced i j same hj).trans hi)
    push_cast at h
    have cmp := (div_le_div_iff₀ (show (0 : ℝ) < m i + 1 by exact_mod_cast ri)
      (show (0 : ℝ) < m j - 1 by exact_mod_cast rj)).mp h
    exact_mod_cast (show ((m j : ℝ) - 1) * c i ≤ (m i + 1) * c j by linarith only [cmp])
  · have one : m j = 1 := by have := hm j; lia
    rw [one, sub_self, zero_mul]
    exact mul_nonneg (by have := hm i; lia) (hc j).le

theorem mem_of_pairwise {c m : ι → ℤ} {budget : ℤ} (hc : ∀ i, 0 < c i)
    (hm : Feasible budget m) (cut : ∀ i j, (m j - 1) * c i ≤ (m i + 1) * c j) (a : ι) :
    lower budget (Fintype.card ι) (∑ i, c i) (c a) ≤ m a ∧
      m a ≤ upper budget (Fintype.card ι) (∑ i, c i) (c a) := by
  classical
  let others := (univ : Finset ι).erase a
  let total := ∑ i, c i
  let bins : ℤ := Fintype.card ι
  have hT : 0 < total := Finset.sum_pos (fun i _ => hc i) ⟨a, mem_univ a⟩
  have counts : ∑ i ∈ others, c i = total - c a :=
    eq_sub_of_add_eq (sum_erase_add _ _ (mem_univ a))
  have mass : ∑ i ∈ others, m i = budget - m a :=
    eq_sub_of_add_eq ((sum_erase_add _ _ (mem_univ a)).trans hm.2)
  have card : (others.card : ℤ) = bins - 1 := by
    have pos : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨a⟩
    simp [others, bins, card_erase_of_mem, Nat.cast_sub (by lia : 1 ≤ Fintype.card ι)]
  have floor := sum_le_sum (s := others) (fun j _ => show (1 : ℤ) ≤ m j by have := hm.1 j; lia)
  simp only [sum_const, nsmul_eq_mul, mul_one, card, mass] at floor
  have lo := sum_le_sum (s := others) (fun j _ => cut a j)
  rw [← sum_mul, ← mul_sum, sum_sub_distrib] at lo
  simp only [sum_const, nsmul_eq_mul, mul_one, card, mass, counts] at lo
  have hi := sum_le_sum (s := others) (fun j _ => cut j a)
  rw [← mul_sum, ← sum_mul, sum_add_distrib] at hi
  simp only [sum_const, nsmul_eq_mul, mul_one, card, mass, counts] at hi
  have lo' : -(m a + 1) ≤ -(c a * (budget - bins + 2)) / total :=
    (Int.le_ediv_iff_mul_le hT).2 (by nlinarith only [lo])
  have hi' : m a - 1 ≤ c a * (budget + bins - 2) / total :=
    (Int.le_ediv_iff_mul_le hT).2 (by nlinarith only [hi])
  rw [lower_as_ceiling _ _ _ _ hT]
  change max 1 _ ≤ m a ∧ m a ≤ min (budget - bins + 1) _
  exact ⟨max_le (by have := hm.1 a; lia) (by lia), le_min (by lia) (by lia)⟩

theorem width [Nonempty ι] (c : ι → ℤ) (hc : ∀ i, 0 < c i) (budget : ℤ) :
    (∑ i, (upper budget (Fintype.card ι) (∑ j, c j) (c i) -
      lower budget (Fintype.card ι) (∑ j, c j) (c i))) ≤ 4 * (Fintype.card ι : ℤ) - 4 := by
  classical
  let total := ∑ i, c i
  let bins : ℤ := Fintype.card ι
  let span i := upper budget bins total (c i) - lower budget bins total (c i)
  have hT : 0 < total := sum_pos (fun i _ => hc i) univ_nonempty
  have point (i) : (span i - 2) * total ≤ (2 * bins - 4) * c i := by
    let p := c i * (budget - bins + 2) - 1
    let q := c i * (budget + bins - 2)
    have l : p / total ≤ lower budget bins total (c i) := le_max_right ..
    have u : upper budget bins total (c i) ≤ q / total + 1 := min_le_right ..
    have a := mul_le_mul_of_nonneg_right (sub_le_sub u l) hT.le
    have b := Int.ediv_mul_le q hT.ne'
    have d := Int.lt_mul_ediv_self_add (x := p) hT
    change (upper budget bins total (c i) - lower budget bins total (c i) - 2) * total ≤ _
    dsimp [p, q] at a b d
    nlinarith only [a, b, d]
  have h := sum_le_sum (s := univ) (fun i _ => point i)
  rw [← sum_mul, ← mul_sum, sum_sub_distrib] at h
  suffices answer : (∑ i, span i) ≤ 4 * bins - 4 by
    simpa only [span, bins, total] using answer
  apply (mul_le_mul_iff_left₀ hT).mp
  have e : (∑ _ : ι, (2 : ℤ)) = bins * 2 := by simp [bins]
  rw [e] at h
  change ((∑ i, span i) - bins * 2) * total ≤ (2 * bins - 4) * total at h
  nlinarith only [h]

theorem balanced_of_optimal {c m : ι → ℤ} {budget : ℤ}
    (hm : Feasible budget m) (best : ∀ v, Feasible budget v → score c v ≤ score c m)
    {i j : ι} (distinct : i ≠ j) (donor : 1 < m j) :
    loss (c i) (m i + 1) ≤ loss (c j) (m j) := by
  classical
  let step (x : ι) : ℤ := (if x = i then 1 else 0) - (if x = j then 1 else 0)
  let v (x : ι) := m x + step x
  have pos (x) : 0 < v x := by
    have hx := hm.1 x
    by_cases xi : x = i <;> by_cases xj : x = j <;> simp_all [v, step]
    lia
  have mass : ∑ x, v x = budget := by
    simp [v, step, sum_add_distrib, sum_sub_distrib, hm.2]
  have delta (x) : (c x : ℝ) * Real.log (v x) - (c x : ℝ) * Real.log (m x) =
      (if x = i then loss (c i) (m i + 1) else 0) -
      (if x = j then loss (c j) (m j) else 0) := by
    by_cases xi : x = i <;> by_cases xj : x = j <;> simp_all [v, step, loss, sub_eq_add_neg, mul_add]
  have difference := sum_congr (s₁ := (univ : Finset ι)) rfl (fun x _ => delta x)
  simp only [sum_sub_distrib, sum_ite_eq', mem_univ, ite_true] at difference
  have maximal := best v ⟨pos, mass⟩
  unfold score at maximal
  linarith only [difference, maximal]

theorem mem_of_optimal {c m : ι → ℤ} {budget : ℤ} (hc : ∀ i, 0 < c i)
    (hm : Feasible budget m) (best : ∀ v, Feasible budget v → score c v ≤ score c m) (a : ι) :
    lower budget (Fintype.card ι) (∑ i, c i) (c a) ≤ m a ∧
      m a ≤ upper budget (Fintype.card ι) (∑ i, c i) (c a) := by
  exact mem_of_pairwise hc hm (pairwise hc hm.1 (fun _ _ h d => balanced_of_optimal hm best h d)) a

theorem exists_optimal [Nonempty ι] (c : ι → Int) (budget : Int) (enough : Fintype.card ι ≤ budget) :
    ∃ m, Feasible budget m ∧ ∀ v, Feasible budget v → score c v ≤ score c m := by
  classical
  let first : ι := Classical.choice inferInstance
  let initial (i : ι) : Int := 1 + if i = first then budget - Fintype.card ι else 0
  have initial_ok : Feasible budget initial := by
    constructor
    · intro i
      simp only [initial]
      split <;> lia
    · simp [initial, sum_add_distrib]
  let candidates := (Fintype.piFinset (fun _ : ι => Icc 1 budget)).filter (Feasible budget)
  have mem (v : ι → Int) : v ∈ candidates ↔ Feasible budget v := by
    refine ⟨fun h => (mem_filter.mp h).2, fun h => mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, h⟩⟩
    intro i
    have bound := single_le_sum (s := (univ : Finset ι)) (f := v) (fun j _ => (h.1 j).le) (mem_univ i)
    exact mem_Icc.mpr ⟨by have := h.1 i; lia, bound.trans_eq h.2⟩
  obtain ⟨m, hm, maximal⟩ := candidates.exists_max_image (score c) ⟨initial, (mem _).mpr initial_ok⟩
  exact ⟨m, (mem _).mp hm, fun v hv => maximal v ((mem _).mpr hv)⟩

def likelihoodProduct (c m : ι → Int) : Int := ∏ i, m i ^ (c i).toNat

theorem log_likelihoodProduct {c m : ι → Int} (hc : ∀ i, 0 ≤ c i) (hm : ∀ i, 0 < m i) :
    Real.log (likelihoodProduct c m) = score c m := by
  unfold likelihoodProduct score
  push_cast
  rw [Real.log_prod (fun i _ => pow_ne_zero _ (by exact_mod_cast (hm i).ne'))]
  apply sum_congr rfl
  intro i _
  rw [Real.log_pow]
  have cast : ((c i).toNat : ℝ) = c i := by exact_mod_cast Int.toNat_of_nonneg (hc i)
  rw [cast]

theorem likelihood_le_iff {c m v : ι → Int} (hc : ∀ i, 0 ≤ c i)
    (hm : ∀ i, 0 < m i) (hv : ∀ i, 0 < v i) :
    likelihoodProduct c m ≤ likelihoodProduct c v ↔ score c m ≤ score c v := by
  have pos (f : ι → Int) (hf : ∀ i, 0 < f i) : (0 : ℝ) < likelihoodProduct c f := by
    exact_mod_cast Finset.prod_pos (fun i _ => pow_pos (hf i) (c i).toNat)
  rw [← log_likelihoodProduct hc hm, ← log_likelihoodProduct hc hv,
    Real.log_le_log_iff (pos _ hm) (pos _ hv)]
  exact_mod_cast Iff.rfl

end Window

theorem cheapest_sum_le {α R : Type*} [DecidableEq α] [AddCommGroup R] [LinearOrder R]
    [IsOrderedCancelAddMonoid R]
    {a b : Finset α} (cost : α → R) (size : a.card = b.card)
    (cheapest : ∀ i ∈ a, ∀ j ∈ b, j ∉ a → cost i ≤ cost j) :
    ∑ i ∈ a, cost i ≤ ∑ j ∈ b, cost j := by
  classical
  apply sum_sdiff_le_sum_sdiff.mp
  let e : ↥(a \ b) ≃ ↥(b \ a) := Fintype.equivOfCardEq (by simpa using card_sdiff_comm size)
  have smaller (i : ↥(a \ b)) : cost i.val ≤ cost (e i).val :=
    cheapest _ (mem_sdiff.mp i.property).1 _ (mem_sdiff.mp (e i).property).1
      (mem_sdiff.mp (e i).property).2
  have h := sum_le_sum (s := univ) (fun i _ => smaller i)
  rw [e.sum_comp (fun j => cost j.val)] at h
  simpa only [Finset.univ_eq_attach, Finset.sum_attach] using h

end FrequencyNormalisation
