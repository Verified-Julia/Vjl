/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.Compositions
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

set_option Elab.async false

namespace Compositions

def cg : Int → Nat → Int → List Int
  | _, 0, part => [part]
  | m, k + 1, part => if m.fmod 2 = 1 then part :: cg (m.fdiv 2) k 1 else cg (m.fdiv 2) k (part + 1)

theorem fmod_two (k : Int) : k.fmod 2 = k % 2 := Int.fmod_eq_emod_of_nonneg _ (by decide)

theorem fdiv_two (k : Int) : k.fdiv 2 = k / 2 := Int.fdiv_eq_ediv_of_nonneg _ (by decide)

theorem cg_pos (m : Int) (k : Nat) (p : Int) (hp : 1 ≤ p) : ∀ x ∈ cg m k p, 1 ≤ x := by
  induction k generalizing m p with
  | zero => simpa [cg] using hp
  | succ k ih =>
    simp only [cg]
    split
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact hp
      · exact ih _ _ (Int.le_refl _) x hx
    · exact ih _ _ (by lia)

theorem cg_sum (m : Int) (k : Nat) (p : Int) : (cg m k p).sum = p + k := by
  induction k generalizing m p with
  | zero => simp [cg]
  | succ k ih =>
    simp only [cg]
    split
    · simp [ih]; lia
    · rw [ih]; lia

theorem cg_head (m : Int) (k : Nat) (p : Int) : ∃ h t, cg m k p = h :: t ∧ p ≤ h := by
  induction k generalizing m p with
  | zero => exact ⟨p, [], rfl, Int.le_refl _⟩
  | succ k ih =>
    simp only [cg]
    split
    · exact ⟨p, _, rfl, Int.le_refl _⟩
    · obtain ⟨h, t, e, hh⟩ := ih (m.fdiv 2) (p + 1)
      exact ⟨h, t, e, by lia⟩

private theorem starts_with_part_iff_odd (mask part : Int) (bits : Nat) :
    (cg mask (bits + 1) part).head? = some part ↔ mask.fmod 2 = 1 := by
  by_cases odd : mask.fmod 2 = 1
  · simp [cg, odd]
  · obtain ⟨first, rest, parts, first_ge⟩ := cg_head (mask.fdiv 2) bits (part + 1)
    have larger : first ≠ part := by lia
    simp [cg, odd, parts, larger]

private theorem half_mask_fits {mask : Int} {bits : Nat}
    (fits : 0 ≤ mask ∧ mask < 2 ^ (bits + 1)) : 0 ≤ mask.fdiv 2 ∧ mask.fdiv 2 < 2 ^ bits := by
  rw [Int.pow_succ] at fits
  rw [fdiv_two]
  lia

theorem cg_inj {bits : Nat} {left right : Int} (part : Int)
    (left_fits : 0 ≤ left ∧ left < 2 ^ bits) (right_fits : 0 ≤ right ∧ right < 2 ^ bits)
    (parts : cg left bits part = cg right bits part) : left = right := by
  induction bits generalizing left right part with
  | zero =>
    simp at left_fits right_fits
    lia
  | succ bits decode =>
    have same_bit : left.fmod 2 = 1 ↔ right.fmod 2 = 1 := by
      rw [← starts_with_part_iff_odd left part bits, ← starts_with_part_iff_odd right part bits, parts]
    have same_half : left.fdiv 2 = right.fdiv 2 := by
      have decode_half := fun start => decode start (half_mask_fits left_fits) (half_mask_fits right_fits)
      by_cases marked : left.fmod 2 = 1
      · apply decode_half 1
        simpa [cg, marked, same_bit.mp marked] using parts
      · apply decode_half (part + 1)
        simpa [cg, marked, mt same_bit.mpr marked] using parts
    simp only [fdiv_two] at same_half
    simp only [fmod_two] at same_bit
    lia

theorem two_pow_fits (j : Int) (upper : j ≤ 59) : 1 ≤ (2 : Int) ^ j.toNat ∧ (2 : Int) ^ j.toNat ≤ 2 ^ 59 :=
  ⟨one_le_two_pow _, two_pow_toNat_le (b := 59) upper⟩

theorem two_pow_step (k : Int) (lower : 1 ≤ k) : (2 : Int) ^ k.toNat = 2 * 2 ^ (k - 1).toNat := by
  rw [← two_pow_toNat_succ (by lia), Int.sub_add_cancel]

theorem cg_odd (m part n b : Int) (h : b < n) (hm : m.fmod 2 = 1) :
    cg m (n - b).toNat part = part :: cg (m.fdiv 2) (n - (b + 1)).toNat 1 := by
  rw [show (n - b).toNat = (n - (b + 1)).toNat + 1 by lia, cg, ite_eq_left hm]

theorem cg_even (m part n b : Int) (h : b < n) (hm : ¬m.fmod 2 = 1) :
    cg m (n - b).toNat part = cg (m.fdiv 2) (n - (b + 1)).toNat (part + 1) := by
  rw [show (n - b).toNat = (n - (b + 1)).toNat + 1 by lia, cg, ite_eq_right hm]

structure CgLoop (mask n b m part : Int) (c : List Int) : Prop where
  b_lo : 1 ≤ b
  b_hi : b ≤ n
  part_lo : 1 ≤ part
  part_hi : part ≤ b
  m_lo : 0 ≤ m
  len : (c.length : Int) < b
  acc : c ++ cg m (n - b).toNat part = cg mask (n - 1).toNat 1

vjl_spec composition_of returns fresh
  requires 0 ≤ mask ∧ 1 ≤ n ∧ n ≤ 60
  ensures result = cg mask (n - 1).toNat 1

vjl_loop composition_of.loop1
  invariant CgLoop mask n b m part c
  decreasing n - b

structure PowLoop (n k total : Int) : Prop where
  k_lo : 1 ≤ k
  k_hi : k ≤ n
  tot : total = 2 ^ (k - 1).toNat

structure ResLoop (n mask total : Int) (result : List (List Int)) : Prop where
  lo : 0 ≤ mask
  hi : mask ≤ total
  tot : total = 2 ^ (n - 1).toNat
  len : (result.length : Int) = mask
  elems : ∀ i ∈ irange 1 mask, result⟦i⟧ = cg (i - 1) (n - 1).toNat 1

vjl_spec compositions

vjl_loop compositions.loop1
  invariant PowLoop n k total
  decreasing n - k

vjl_loop compositions.loop2
  invariant ResLoop n mask total result
  decreasing total - mask

vjl_program

theorem verified : Claims := by
  vjl_verify [fdiv_two, two_pow_step, two_pow_fits]
  case «compositions.loop2.inv.loop2.elems» =>
    intro i hi
    rw [mem_irange] at hi
    by_cases h : i ≤ mask
    · rw [idx_append_left _ _ _ hi.1 (by vjl_lia)]
      exact elems i (mem_irange.mpr ⟨hi.1, h⟩)
    · rw [idx_append_right _ _ _ (by vjl_lia), show i - (result.length : Int) = 1 by vjl_lia,
        show i - 1 = mask by vjl_lia, ← composition_of_post]
      rfl
  case «compositions.loop1.inv.loop2.tot» =>
    obtain rfl : k = n := by vjl_lia
    exact tot
  case «compositions.loop2.post(result).2» =>
    intro j hj
    rw [mem_irange] at hj
    rw [elems j (mem_irange.mpr ⟨hj.1, by vjl_lia⟩)]
    refine ⟨fun i hi => cg_pos _ _ _ (Int.le_refl _) _ (idx_mem (mem_irange.mp hi).1 (mem_irange.mp hi).2), ?_⟩
    rw [cg_sum]
    vjl_lia
  case «compositions.loop2.post(result).3» =>
    intro i hi j hj
    rw [mem_irange] at hi hj
    by_cases h : i = j
    · exact Or.inl h
    · refine Or.inr fun e => h ?_
      rw [elems i (mem_irange.mpr ⟨hi.1, by vjl_lia⟩), elems j (mem_irange.mpr ⟨hj.1, by vjl_lia⟩)] at e
      have := cg_inj 1 ⟨by vjl_lia, by vjl_lia⟩ ⟨by vjl_lia, by vjl_lia⟩ e
      vjl_lia
  case «composition_of.loop1.inv.loop1.acc» =>
    rw [List.append_assoc, List.singleton_append, ← cg_odd m part n b (by vjl_lia) ‹m.fmod 2 = 1›]
    exact acc
  case «composition_of.loop1.inv.loop1.2.acc» =>
    rw [← cg_even m part n b (by vjl_lia) ‹¬m.fmod 2 = 1›]
    exact acc
  case «composition_of.loop1.post(c,part)» =>
    rw [← acc, show (n - b).toNat = 0 by vjl_lia]
    rfl

end Compositions
