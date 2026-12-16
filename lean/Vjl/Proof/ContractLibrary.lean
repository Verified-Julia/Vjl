/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.BitStream
import Vjl.Proof.ContractEval

namespace Vjl.Contract.Library

theorem bit_nonneg (x j : Int) : 0 ≤ bit x j := (Eval.bit_bounds x j).1

theorem bit_le_one (x j : Int) : bit x j ≤ 1 := (Eval.bit_bounds x j).2

theorem bit_cases (x j : Int) : bit x j = 0 ∨ bit x j = 1 := by
  have := Eval.bit_bounds x j
  lia

theorem bit_eq (x j : Int) : bit x j = x / 2 ^ j.toNat % 2 := by
  rw [bit, Int.shiftRight_eq_div_pow]
  push_cast
  rfl

theorem bit_zero (x : Int) : bit x 0 = x % 2 := by
  rw [bit_eq]
  simp

theorem bit_succ (x : Int) {j : Int} (h : 0 ≤ j) : bit x (j + 1) = bit (x / 2) j := by
  rw [bit_eq, bit_eq, show (j + 1).toNat = j.toNat + 1 by lia, Int.pow_succ, Int.mul_comm,
    ← Int.ediv_ediv_of_nonneg (by decide)]

theorem bit_lshr {t : IntTy} {x j : Int} (h0 : 0 ≤ x) (h1 : x ≤ t.max) (count : 0 ≤ j ∧ j < t.bits) :
    t.wrap (BitOp.apply t .and (t.wrap (BitOp.apply t .lshr x j)) 1) = bit x j := by
  rw [BitOp.and_one, BitOp.lshr_eq h0 h1 count, bit_eq]

theorem bit_ashr {t : IntTy} {x j : Int} (hx : t.InRange x) (count : 0 ≤ j ∧ j < t.bits) :
    t.wrap (BitOp.apply t .and (t.wrap (BitOp.apply t .ashr x j)) 1) = bit x j := by
  rw [BitOp.and_one, BitOp.ashr_eq hx count, bit_eq]

theorem byte_bit (x : Int) {j : Nat} (hj : j < 8) :
    bit x j = if Nat.testBit (x % 256).toNat j then 1 else 0 := by
  have hr0 : 0 ≤ x % 256 := Int.emod_nonneg x (by decide)
  have hr1 : x % 256 < 256 := Int.emod_lt_of_pos x (by decide)
  rw [Nat.testBit_eq_decide_div_mod_eq]
  have hn : (((x % 256).toNat / 2 ^ j % 2 : Nat) : Int) = (x % 256) / 2 ^ j % 2 := by
    rw [Int.natCast_emod, Int.natCast_ediv, Int.toNat_of_nonneg hr0]
    simp
  rw [bit_eq]
  simp only [Int.toNat_natCast]
  have key : x / 2 ^ j % 2 = (x % 256) / 2 ^ j % 2 := by
    rcases (by lia : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 ∨ j = 7) with
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp only [Int.reducePow] <;> lia
  have hb : (x % 256) / 2 ^ j % 2 = 0 ∨ (x % 256) / 2 ^ j % 2 = 1 := by
    have := Int.emod_nonneg ((x % 256) / 2 ^ j) (by decide : (2 : Int) ≠ 0)
    have := Int.emod_lt_of_pos ((x % 256) / 2 ^ j) (by decide : (0 : Int) < 2)
    lia
  rw [key]
  rcases hb with hb | hb
  · rw [hb]
    have : ¬((x % 256).toNat / 2 ^ j % 2 = 1) := by lia
    simp [this]
  · rw [hb]
    have : (x % 256).toNat / 2 ^ j % 2 = 1 := by lia
    simp [this]

theorem streamBit_eq (d : List Int) (q : Int) : streamBit d q = if Vjl.streamBit d q then 1 else 0 := by
  unfold streamBit Vjl.streamBit Vjl.byteBit
  by_cases hq : 0 ≤ q ∧ q < 8 * (d.length : Int)
  · have h8 : (q % 8).toNat < 8 := by lia
    have hj : q % 8 = ((q % 8).toNat : Int) := by lia
    rw [ite_eq_left hq, hj, byte_bit _ h8]
    simp only [hq, decide_true, Bool.true_and, Int.toNat_natCast, and_self]
  · rw [ite_eq_right hq]
    simp [hq]

theorem readBits_eq_streamBits (d : List Int) (p : Int) (n : Nat) : readBits d p n = (Vjl.streamBits d p n : Int) := by
  induction n generalizing p with
  | zero => rfl
  | succ n ih =>
    rw [readBits, Vjl.streamBits, ih, streamBit_eq]
    split <;> simp

theorem readBits_nonneg (d : List Int) (p : Int) (n : Nat) : 0 ≤ readBits d p n := (Eval.readBits_bounds d p n).1

theorem readBits_lt (d : List Int) (p : Int) (n : Nat) : readBits d p n < 2 ^ n := (Eval.readBits_bounds d p n).2

theorem readBits_zero (d : List Int) (p : Int) : readBits d p 0 = 0 := rfl

theorem readBits_one (d : List Int) (p : Int) : readBits d p 1 = streamBit d p := by
  simp [readBits]

theorem readBits_add (d : List Int) (p : Int) (a b : Nat) :
    readBits d p (a + b) = readBits d p a + 2 ^ a * readBits d (p + a) b := by
  simp only [readBits_eq_streamBits, Vjl.streamBits_add]
  push_cast
  rfl

theorem readBits_mod (d : List Int) (p : Int) {n k : Nat} (h : k ≤ n) :
    readBits d p n % 2 ^ k = readBits d p k := by
  rw [readBits_eq_streamBits, readBits_eq_streamBits, ← Vjl.streamBits_mod d p n k h]
  push_cast
  rfl

theorem readBits_div (d : List Int) (p : Int) {n k : Nat} (h : k ≤ n) :
    readBits d p n / 2 ^ k = readBits d (p + k) (n - k) := by
  rw [readBits_eq_streamBits, readBits_eq_streamBits, ← Vjl.streamBits_div d p n k h]
  push_cast
  rfl

theorem readBits_past (d : List Int) (p : Int) (a b : Nat) (h : 8 * (d.length : Int) ≤ p + a) :
    readBits d p (a + b) = readBits d p a := by
  rw [readBits_eq_streamBits, readBits_eq_streamBits, Vjl.streamBits_past d p a b h]

theorem readBits_byte (d : List Int) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ d.length) :
    readBits d (8 * (k - 1)) 8 = d⟦k⟧ % 256 := by
  rw [readBits_eq_streamBits, Vjl.streamBits_byte d k h1 h2]
  have : 0 ≤ d⟦k⟧ % 256 := Int.emod_nonneg _ (by decide)
  lia

theorem lsbBits_nonneg (d : List Int) (p n : Int) : 0 ≤ lsbBits d p n := (Eval.lsbBits_bounds d p n).1

theorem lsbBits_lt (d : List Int) (p n : Int) : lsbBits d p n < 2 ^ n.toNat := (Eval.lsbBits_bounds d p n).2

theorem slice_eq_slice {α : Type} (xs : List α) {a b : Int} (h1 : 1 ≤ a) (h2 : b ≤ xs.length) :
    slice xs a b = Vjl.slice xs a b := by
  unfold slice Vjl.slice
  rw [show max a 1 = a by lia, show min b (xs.length : Int) = b by lia]

theorem length_slice {α : Type} (xs : List α) (a b : Int) :
    ((slice xs a b).length : Int) = max 0 (min b xs.length - max a 1 + 1) := by
  unfold slice
  simp only [List.length_take, List.length_drop]
  lia

theorem count_eq_length_filter (xs : List Int) (p : Int → Prop) [DecidablePred p] :
    (xs.map fun k => if p k then (1 : Int) else 0).sum = ((xs.filter fun k => decide (p k)).length : Int) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases hx : p x <;> simp [hx, ih] <;> lia

theorem le_maximum : ∀ {xs : List Int} {x : Int}, x ∈ xs → x ≤ maximum xs
  | [], _, h => absurd h List.not_mem_nil
  | [_], _, h => by
    rw [List.mem_singleton.mp h]
    exact Int.le_refl _
  | a :: b :: rest, x, h => by
    rw [maximum]
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact Int.le_max_left _ _
    · exact Int.le_trans (le_maximum h) (Int.le_max_right _ _)

theorem maximum_mem : ∀ {xs : List Int}, xs ≠ [] → maximum xs ∈ xs
  | [], h => absurd rfl h
  | [_], _ => List.mem_singleton.mpr rfl
  | a :: b :: rest, _ => by
    rw [maximum]
    rcases Int.le_total a (maximum (b :: rest)) with h | h
    · rw [Int.max_eq_right h]
      exact List.mem_cons_of_mem _ (maximum_mem (List.cons_ne_nil _ _))
    · rw [Int.max_eq_left h]
      exact List.mem_cons_self

theorem minimum_le : ∀ {xs : List Int} {x : Int}, x ∈ xs → minimum xs ≤ x
  | [], _, h => absurd h List.not_mem_nil
  | [_], _, h => by
    rw [List.mem_singleton.mp h]
    exact Int.le_refl _
  | a :: b :: rest, x, h => by
    rw [minimum]
    rcases List.mem_cons.mp h with h | h
    · rw [h]
      exact Int.min_le_left _ _
    · exact Int.le_trans (Int.min_le_right _ _) (minimum_le h)

theorem minimum_mem : ∀ {xs : List Int}, xs ≠ [] → minimum xs ∈ xs
  | [], h => absurd rfl h
  | [_], _ => List.mem_singleton.mpr rfl
  | a :: b :: rest, _ => by
    rw [minimum]
    rcases Int.le_total a (minimum (b :: rest)) with h | h
    · rw [Int.min_eq_left h]
      exact List.mem_cons_self
    · rw [Int.min_eq_right h]
      exact List.mem_cons_of_mem _ (minimum_mem (List.cons_ne_nil _ _))

theorem firstTrue_spec : ∀ {bs : List Bool} {i : Nat}, firstTrue bs = some i →
    bs[i]? = some true ∧ ∀ j < i, bs[j]? = some false
  | [], _, h => by simp [firstTrue] at h
  | true :: _, i, h => by
    simp only [firstTrue, Option.some.injEq] at h
    subst h
    exact ⟨rfl, fun _ hj => absurd hj (Nat.not_lt_zero _)⟩
  | false :: rest, i, h => by
    simp only [firstTrue, Option.map_eq_some_iff] at h
    obtain ⟨k, hk, rfl⟩ := h
    obtain ⟨found, before⟩ := firstTrue_spec hk
    refine ⟨found, fun j hj => ?_⟩
    cases j with
    | zero => rfl
    | succ j => exact before j (Nat.lt_of_succ_lt_succ hj)

theorem firstTrue_none : ∀ {bs : List Bool}, firstTrue bs = none → ∀ b ∈ bs, b = false
  | [], _, b, hb => absurd hb List.not_mem_nil
  | true :: _, h, _, _ => by simp [firstTrue] at h
  | false :: rest, h, b, hb => by
    simp only [firstTrue, Option.map_eq_none_iff] at h
    rcases List.mem_cons.mp hb with hb | hb
    · exact hb
    · exact firstTrue_none h b hb

end Vjl.Contract.Library
