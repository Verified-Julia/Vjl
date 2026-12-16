/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import FrequencyNormalisation.Pool

open Vjl Vjl.Logic Finset

namespace FrequencyNormalisation

section Contract

def permitted (count frequency : Int) : Prop := if count = 0 then frequency = 0 else 1 ≤ frequency

def mass (n : Int) (f : Int → Int) : Int := ((irange 1 n).map f).sum

theorem mass_entries (ys : List Int) : mass ys.length (fun i => ys⟦i⟧) = ys.sum := by
  simpa [mass] using congrArg List.sum (map_eachindex ys id)

def product (xs : List Int) (n : Int) (f : Int → Int) : Int :=
  ((irange 1 n).map (fun i => f i ^ xs⟦i⟧.toNat)).prod

structure Eligible (xs : List Int) (n budget : Int) (f : Int → Int) : Prop where
  support : ∀ i ∈ irange 1 n, permitted xs⟦i⟧ (f i)
  sum : mass n f = budget

private def NoBetter (xs : List Int) (n remaining acc score : Int) : Prop :=
  ∀ f, Eligible xs n remaining f → acc * product xs n f ≤ score

private theorem restrict_competitor {xs : List Int} {n remaining acc score a : Int}
    (hn : 0 ≤ n) (allowed : permitted xs⟦n+1⟧ a) (best : NoBetter xs (n+1) remaining acc score) :
    NoBetter xs n (remaining-a) (acc * a ^ xs⟦n+1⟧.toNat) score := by
  intro f feasible
  let g := Function.update f (n+1) a
  have appended {α : Type} (P : Int → Int → α) :
      (irange 1 (n+1)).map (fun i => P i (g i)) = (irange 1 n).map (fun i => P i (f i)) ++ [P (n+1) a] := by
    rw [irange_snoc (by lia : 1 ≤ n+1), List.map_append]
    congr 1
    · apply List.map_congr_left
      intro i hi
      have := (mem_irange.mp hi).2
      simp only [g, Function.update_of_ne (by lia : i ≠ n+1)]
    · simp [g]
  have support : ∀ i ∈ irange 1 (n+1), permitted xs⟦i⟧ (g i) := by
    rw [irange_snoc (by lia : 1 ≤ n+1)]
    simp only [List.mem_append, List.mem_singleton]
    rintro i (hi | rfl)
    · have := (mem_irange.mp hi).2
      simpa only [g, Function.update_of_ne (by lia : i ≠ n+1)] using feasible.support i hi
    · simpa [g] using allowed
  have mass_g : mass (n+1) g = mass n f + a := by
    simpa [mass] using congrArg List.sum (appended (fun _ x => x))
  have score_g := best g ⟨support, by rw [mass_g, feasible.sum]; lia⟩
  simpa only [product, appended (fun i x => x ^ xs⟦i⟧.toNat), List.prod_append, List.prod_singleton,
    mul_left_comm, mul_comm, mul_assoc] using score_g

open Specs renaming likelihood → likelihood
open Specs renaming dominates_allocations.value → dominates

private theorem likelihood_eval (xs ys : List Int) (n : Nat) (hx : n ≤ xs.length)
    (hy : n ≤ ys.length) (nn : ∀ c ∈ xs, 0 ≤ c) :
    likelihood xs ys n = product xs n (fun i => ys⟦i⟧) ∧
      Specs.likelihood.ok xs ys n = true := by
  induction n with
  | zero =>
    rw [likelihood, Specs.likelihood.ok]
    simp [product, irange]
  | succ n ih =>
    obtain ⟨prev, defined⟩ := ih (by lia) (by lia)
    have nx : 1 ≤ (n : Int)+1 ∧ (n : Int)+1 ≤ xs.length := by lia
    have ny : 1 ≤ (n : Int)+1 ∧ (n : Int)+1 ≤ ys.length := by lia
    have nonneg := nn _ (Vjl.idx_mem nx.1 nx.2)
    rw [likelihood, Specs.likelihood.ok]
    simp only [Nat.cast_succ]
    rw [ite_eq_right (by lia), show (n : Int)+1-1 = n by lia, prev]
    constructor
    · unfold product
      rw [irange_snoc (by lia : 1 ≤ (n : Int)+1)]
      simp
    · apply decide_eq_true
      intro _
      exact ⟨defined, ny, nx, nonneg⟩

private theorem dominates_defined (xs : List Int) (n : Nat) (bound : n ≤ xs.length)
    (nn : ∀ c ∈ xs, 0 ≤ c) (remaining acc score : Int) :
    Specs.dominates_allocations.value.ok xs n remaining acc score = true := by
  induction n generalizing remaining acc score with
  | zero =>
    rw [Specs.dominates_allocations.value.ok]
    simp
  | succ n ih =>
    rw [Specs.dominates_allocations.value.ok]
    simp only [Nat.cast_succ, add_sub_cancel_right]
    apply decide_eq_true
    intro _
    have nx : 1 ≤ (n : Int)+1 ∧ (n : Int)+1 ≤ xs.length := by lia
    have nonneg := nn _ (Vjl.idx_mem nx.1 nx.2)
    exact ⟨nx, fun _ => ih (by lia) _ _ _, fun _ a _ _ => ⟨nx, nonneg, ih (by lia) _ _ _⟩⟩

private theorem dominates_holds (xs : List Int) (n : Nat) (bound : n ≤ xs.length)
    (nn : ∀ c ∈ xs, 0 ≤ c) (remaining acc score : Int) (best : NoBetter xs n remaining acc score) :
    dominates xs n remaining acc score = true := by
  induction n generalizing remaining acc score with
  | zero =>
    rw [dominates]
    simp only [Nat.cast_zero, le_refl, ite_eq_left, decide_eq_true_eq]
    by_cases zero : remaining = 0
    · have e : Eligible xs 0 remaining (fun _ => 0) :=
        ⟨by intro i hi; have := mem_irange.mp hi; lia, by simp [mass, irange, zero]⟩
      exact Or.inr (by simpa [product, irange] using best _ e)
    · exact Or.inl zero
  | succ n ih =>
    have nx : 1 ≤ (n : Int)+1 ∧ (n : Int)+1 ≤ xs.length := by lia
    have nonneg := nn _ (Vjl.idx_mem nx.1 nx.2)
    rw [dominates]
    simp only [Nat.cast_succ, ite_eq_right (show ¬(n : Int)+1 ≤ 0 by lia), add_sub_cancel_right]
    by_cases zero : xs⟦(n : Int)+1⟧ = 0
    · rw [ite_eq_left ⟨nx,zero⟩]
      have tail := restrict_competitor (n := (n : Int)) (a := 0) (by lia)
        (by simp [permitted, zero]) best
      apply ih (by lia) _ _ _
      simpa [zero] using tail
    · rw [ite_eq_right (fun h => zero h.2)]
      apply decide_eq_true
      intro a ha
      have pos := (mem_irange.mp ha).1
      refine ⟨nx, nonneg, dominates_defined xs n (by lia) nn _ _ _, ih (by lia) _ _ _ ?_⟩
      apply restrict_competitor (by lia) _ best
      simpa [permitted, zero] using pos

theorem ensures_of_optimal {xs ys : List Int} {M : Int} (nn : ∀ c ∈ xs, 0 ≤ c)
    (active : 0 < activeRows xs) (enough : activeRows xs ≤ M) (length : ys.length = xs.length)
    (ok : Eligible xs xs.length M (fun i => ys⟦i⟧))
    (best : ∀ f, Eligible xs xs.length M f →
      product xs xs.length f ≤ product xs xs.length (fun i => ys⟦i⟧)) :
    frequency_normalisation.ensures xs M ys := by
  have rows := activeRows_spec xs
  have evaluate := likelihood_eval xs ys xs.length le_rfl (by lia) nn
  have dominates_all := dominates_holds xs xs.length le_rfl nn M 1 (likelihood xs ys xs.length)
    (fun f hf => by simpa [evaluate.1] using best f hf)
  have m : ys.sum = M := by rw [← mass_entries, length]; exact ok.sum
  change (_ → _) ∧ (_ → _)
  refine ⟨fun bad => False.elim (by rcases bad with bad | bad <;> lia), fun _ => ?_⟩
  refine ⟨⟨by exact_mod_cast length, m, fun i hi => ?_⟩, evaluate.2,
    dominates_defined _ _ le_rfl nn _ _ _, dominates_all⟩
  have p := ok.support i hi
  unfold Specs.supported_frequency
  by_cases z : xs⟦i⟧ = 0 <;> simpa [permitted, z] using p

end Contract

end FrequencyNormalisation
