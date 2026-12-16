/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Gen.SpecModel
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace SpecModel

def total (d : List Int) (n : Nat) : Nat := ((d.take n).map Int.toNat).sum

theorem total_step (d : List Int) (hd : ∀ x ∈ d, IntTy.u8.InRange x) (k : Nat) (hk : k < d.length) :
    (total d (k + 1) : Int) = total d k + d⟦(k : Int) + 1⟧ := by
  have h0 : 0 ≤ d[k] := (hd _ (List.getElem_mem hk)).1
  rw [idx_succ_getElem d hk]
  simp only [total, List.take_add_one, List.getElem?_eq_getElem hk, Option.toList_some, List.map_append,
    List.sum_append, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  lia

theorem total_full (d : List Int) (k : Nat) (hk : d.length ≤ k) : total d (k + 1) = total d k := by
  simp only [total, List.take_of_length_le hk, List.take_of_length_le (Nat.le_succ_of_le hk)]

theorem byte_total_eq (d : List Int) (hd : ∀ x ∈ d, IntTy.u8.InRange x) (n : Int) :
    Specs.byte_total d n = total d n.toNat := by
  rw [Specs.byte_total]
  by_cases h : n ≤ 0
  · rw [ite_eq_left h, show n.toNat = 0 by lia]
    rfl
  · have ih := byte_total_eq d hd (n - 1)
    obtain ⟨k, rfl⟩ : ∃ k : Nat, n = k + 1 := ⟨(n - 1).toNat, by lia⟩
    rw [ite_eq_right h, ih, show (k : Int) + 1 - 1 = k by lia, show ((k : Int) + 1).toNat = k + 1 by lia,
      Int.toNat_natCast]
    by_cases hk : k < d.length
    · rw [ite_eq_left (by lia), total_step d hd k hk]
      lia
    · rw [ite_eq_right (by lia), total_full d k (by lia)]
      lia
termination_by n.toNat
decreasing_by lia

theorem byte_le (d : List Int) (hd : ∀ x ∈ d, IntTy.u8.InRange x) (i : Int) : 0 ≤ d⟦i⟧ ∧ d⟦i⟧ ≤ 255 :=
  Model.inRange_idx_of hd i

/--
error: vjl_model: the model of SpecModel.Specs.byte_total refers to it, directly or through other models
-/
#guard_msgs in
vjl_model Specs.byte_total => fun d n => Specs.byte_total d n + 0

vjl_model byte_total => fun d n => (total d n.toNat : Int)

vjl_model checksum => fun d => ((total d d.length % 251 : Nat) : Int)

vjl_model ascii => fun d n => ∀ k, 1 ≤ k → k ≤ n → d⟦k⟧ < 128 requires n ≤ d.length by
  intro d n hn
  simp only [Specs.ascii, Specs.ascii.d, mem_irange]
  refine ⟨⟨fun h k h1 h2 => (h k ⟨h1, h2⟩).2, fun h k hk => ⟨by lia, h k hk.1 hk.2⟩⟩, ?_⟩
  exact fun k hk _ => by lia

/-- error: vjl_model: SpecModel.Specs.checksum already has a model -/
#guard_msgs in
vjl_model checksum => fun d => (0 : Int)

vjl_spec sum_bytes
vjl_loop sum_bytes.loop1
  invariant 1 ≤ i ∧ i ≤ d.length + 1 ∧ s = total d (i - 1).toNat ∧ s ≤ 255 * (i - 1)
  decreasing d.length + 1 - i
vjl_spec check
vjl_spec first_ascii
vjl_program

theorem first_ascii.proof : first_ascii.Obligations := by
  vjl_auto2
  case «first_ascii.entry.post(d).1» =>
    guard_target =ₛ Obl Kind.post "first_ascii.entry.post(d).1"
      (decide (d⟦1⟧ < 128) = true → ∀ (k : Int), 1 ≤ k → k ≤ 1 → d⟦k⟧ < 128)
    intro h k h1 h2
    obtain rfl : k = 1 := by lia
    simpa using h
  case «first_ascii.entry.post(d).2» =>
    intro h all
    exact h (by simpa using all 1 (Int.le_refl 1) (Int.le_refl 1))

theorem verified : Claims := by
  vjl_verify
  case «byte_total.model» =>
    intro d n hd _ _
    exact byte_total_eq d hd n
  case «checksum.model» =>
    intro d hd hl
    unfold Specs.checksum
    vjl_models
    guard_target =ₛ Int.fmod ↑(total d (↑d.length : Int).toNat) 251 = ↑(total d d.length % 251)
    rw [Int.toNat_natCast, Int.fmod_eq_emod_of_nonneg _ (by decide)]
    lia
  case «first_total.entry.goal» =>
    rename_i h
    exact h (inRange_i64.mpr (by have := byte_le d d_elems 1; lia))
  case «first_total.entry.post.add(d).2» =>
    show _ = _
    have take : total (slice d 1 1) (Int.toNat 1) = total d (0 + 1) := by
      simp [total, slice, List.take_take]
    rw [take, total_step d d_elems 0 (by lia)]
    simp [total]
  case «sum_bytes.entry.inv.loop1.3» => rfl
  case «sum_bytes.loop1.overflow.add(s,d,i)» =>
    have := byte_le d d_elems i
    vjl_lia
  case «sum_bytes.loop1.inv.loop1.3» =>
    obtain ⟨k, rfl⟩ : ∃ k : Nat, i = k + 1 := ⟨(i - 1).toNat, by lia⟩
    show _ = _
    rw [inv₃, show (k : Int) + 1 - 1 = k by lia, show (k : Int) + 1 + 1 - 1 = (k + 1 : Nat) by lia,
      Int.toNat_natCast, Int.toNat_natCast, total_step d d_elems k (by lia)]
  case «sum_bytes.loop1.inv.loop1.4» =>
    have := byte_le d d_elems i
    vjl_lia
  case «sum_bytes.loop1.goal» =>
    rename_i h
    exact h (inRange_i64.mpr (by have := byte_le d d_elems i; lia))
  case «sum_bytes.loop1.post(s)» =>
    guard_target =ₛ Obl Kind.post "sum_bytes.loop1.post(s)" (s = ↑(total d (↑d.length : Int).toNat))
    show _ = _
    rw [inv₃, show i - 1 = d.length by lia]
  case «check.entry.post.mod(res)» =>
    guard_hyp sum_bytes_post :ₛ res = ↑(total d (↑d.length : Int).toNat)
    show _ = _
    rw [sum_bytes_post, Int.toNat_natCast, Int.fmod_eq_emod_of_nonneg _ (by decide)]
    lia

end SpecModel
