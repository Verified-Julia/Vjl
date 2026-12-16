/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Bitwise

namespace Vjl

def byteBit (x : Int) (j : Nat) : Bool := Nat.testBit (x % 256).toNat j

def streamBit (d : List Int) (q : Int) : Bool :=
  decide (0 ≤ q ∧ q < 8 * d.length) && byteBit d⟦q / 8 + 1⟧ (q % 8).toNat

def streamBits (d : List Int) (p : Int) : Nat → Nat
  | 0 => 0
  | n + 1 => (if streamBit d p then 1 else 0) + 2 * streamBits d (p + 1) n

theorem testBit_streamBits (d : List Int) (p : Int) (n i : Nat) :
    (streamBits d p n).testBit i = (decide (i < n) && streamBit d (p + i)) := by
  induction n generalizing p i with
  | zero => simp [streamBits]
  | succ n ih =>
    have hb : (if streamBit d p then 1 else 0) < 2 ^ 1 := by split <;> decide
    rw [streamBits, Nat.add_comm, show 2 * streamBits d (p + 1) n = 2 ^ 1 * streamBits d (p + 1) n by
      rw [Nat.pow_one], Nat.testBit_two_pow_mul_add _ hb]
    cases i with
    | zero => cases h : streamBit d p <;> simp [h]
    | succ i =>
      rw [ite_eq_right (by lia), ih, show i + 1 - 1 = i by lia, show p + 1 + (i : Int) = p + ((i + 1 : Nat) : Int) by lia]
      simp only [Nat.add_lt_add_iff_right]

theorem streamBits_lt (d : List Int) (p : Int) (n : Nat) : streamBits d p n < 2 ^ n := by
  induction n generalizing p with
  | zero => simp [streamBits]
  | succ n ih =>
    have := ih (p + 1)
    rw [streamBits, Nat.pow_succ]
    split <;> lia

theorem streamBits_add (d : List Int) (p : Int) (a b : Nat) :
    streamBits d p (a + b) = streamBits d p a + 2 ^ a * streamBits d (p + a) b := by
  induction a generalizing p with
  | zero => simp [streamBits]
  | succ a ih =>
    rw [show a + 1 + b = (a + b) + 1 by lia, streamBits, streamBits, ih, Nat.pow_succ,
      show p + 1 + (a : Int) = p + ((a + 1 : Nat) : Int) by lia, Nat.mul_add, Nat.add_assoc, Nat.mul_assoc,
      Nat.mul_comm 2 (streamBits _ _ _), Nat.mul_left_comm 2]

theorem streamBits_mod (d : List Int) (p : Int) (n k : Nat) (h : k ≤ n) :
    streamBits d p n % 2 ^ k = streamBits d p k := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by lia⟩
  rw [streamBits_add, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (streamBits_lt _ _ _)]

theorem streamBits_div (d : List Int) (p : Int) (n k : Nat) (h : k ≤ n) :
    streamBits d p n / 2 ^ k = streamBits d (p + k) (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = k + m := ⟨n - k, by lia⟩
  rw [streamBits_add, Nat.add_mul_div_left _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt (streamBits_lt _ _ _),
    Nat.zero_add, Nat.add_sub_cancel_left]

theorem streamBits_past (d : List Int) (p : Int) (a b : Nat) (h : 8 * (d.length : Int) ≤ p + a) :
    streamBits d p (a + b) = streamBits d p a := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_streamBits, testBit_streamBits]
  by_cases hi : i < a
  · simp [hi, show i < a + b by lia]
  · simp only [hi, decide_false, Bool.false_and]
    cases decide (i < a + b) <;> simp [streamBit]
    intro _ _
    lia

theorem streamBits_byte (d : List Int) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ d.length) :
    streamBits d (8 * (k - 1)) 8 = (d⟦k⟧ % 256).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_streamBits]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and, streamBit, byteBit]
    rw [show (8 * (k - 1) + (i : Int)) / 8 + 1 = k by lia,
      show ((8 * (k - 1) + (i : Int)) % 8).toNat = i by lia]
    have hc : 0 ≤ 8 * (k - 1) + (i : Int) ∧ 8 * (k - 1) + (i : Int) < 8 * (d.length : Int) := by lia
    simp [hc]
  · simp only [hi, decide_false, Bool.false_and]
    symm
    apply Nat.testBit_lt_two_pow
    have : (d⟦k⟧ % 256).toNat < 2 ^ 8 := by
      have := Int.emod_lt_of_pos d⟦k⟧ (show (0 : Int) < 256 by decide)
      have := Int.emod_nonneg d⟦k⟧ (show (256 : Int) ≠ 0 by decide)
      lia
    exact Nat.lt_of_lt_of_le this (Nat.pow_le_pow_right (by decide) (by lia))

theorem streamBits_take (d : List Int) (m p : Int) (n : Nat) (h0 : 0 ≤ m) (h1 : m ≤ d.length)
    (h : p + n ≤ 8 * m) : streamBits (d.take m.toNat) p n = streamBits d p n := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [testBit_streamBits, testBit_streamBits]
  by_cases hi : i < n
  · have hl : ((d.take m.toNat).length : Int) = m := by
      rw [List.length_take, Nat.min_eq_left (by lia)]
      lia
    simp only [hi, decide_true, Bool.true_and, streamBit, hl]
    by_cases hp : 0 ≤ p + i
    · have hlt : p + i < 8 * m := by lia
      have hlt' : p + i < 8 * (d.length : Int) := by lia
      simp only [hp, hlt, hlt', and_self, decide_true, Bool.true_and]
      rw [idx_take _ _ _ (by lia) (by lia)]
    · simp [hp]
  · simp [hi]

theorem streamBits_or (d : List Int) (p : Int) (w c k : Nat) (h : c ≤ w) :
    streamBits d p w ||| streamBits d (p + c) k * 2 ^ c = streamBits d p (max w (c + k)) := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_mul_two_pow, testBit_streamBits, testBit_streamBits, testBit_streamBits]
  by_cases hi : i < c
  · simp [show i < w by lia, show ¬c ≤ i by lia, show i < max w (c + k) by lia]
  · rw [show p + (c : Int) + ((i - c : Nat) : Int) = p + i by lia]
    by_cases h1 : i < w
    · simp [h1, show c ≤ i by lia, show i < max w (c + k) by lia]
    · by_cases h2 : i - c < k
      · simp [h1, h2, show c ≤ i by lia, show i < max w (c + k) by lia]
      · simp [h1, h2, show ¬i < max w (c + k) by lia]

theorem streamBits_trunc (d : List Int) (p : Int) (k c W : Nat) (h : c ≤ W) :
    streamBits d p k * 2 ^ c % 2 ^ W = streamBits d p (min k (W - c)) * 2 ^ c := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mul_two_pow, Nat.testBit_mul_two_pow, testBit_streamBits,
    testBit_streamBits]
  by_cases hi : c ≤ i
  · by_cases hW : i < W
    · simp [hi, hW, show (i - c < min k (W - c)) ↔ i - c < k by lia]
    · simp [hW, show ¬i - c < min k (W - c) by lia]
  · simp [hi]

theorem idx_eq_streamBits {d : List Int} (hb : ∀ x ∈ d, IntTy.u8.InRange x) {k : Int} (h1 : 1 ≤ k)
    (h2 : k ≤ d.length) : d⟦k⟧ = streamBits d (8 * (k - 1)) 8 := by
  rw [streamBits_byte d k h1 h2]
  have := hb _ (idx_mem h1 h2)
  have e : d⟦k⟧ % 256 = d⟦k⟧ := Int.emod_eq_of_lt this.1 (by have := this.2; change d⟦k⟧ ≤ 255 at this; lia)
  rw [e, Int.toNat_of_nonneg this.1]

theorem streamBits_lt_of_le {d : List Int} {p : Int} {n W : Nat} (h : n ≤ W) : streamBits d p n < 2 ^ W :=
  Nat.lt_of_lt_of_le (streamBits_lt d p n) (Nat.pow_le_pow_right (by decide) h)

theorem or_shl_streamBits {t : IntTy} (hs : t.signed = false) (d : List Int) (p : Int) {w c k : Nat} (hc : c ≤ w)
    (hw : w ≤ t.bits) (hct : c < t.bits) :
    t.wrap (BitOp.apply t .or (streamBits d p w : Int)
      (t.wrap (BitOp.apply t .shl (streamBits d (p + c) k : Int) (c : Int)))) =
      streamBits d p (max w (c + min k (t.bits - c))) := by
  have hmax := IntTy.max_eq_width t
  rw [IntTy.width_unsigned hs] at hmax
  have pb : ((2 ^ t.bits : Nat) : Int) = 2 ^ t.bits := Int.natCast_pow 2 t.bits
  have hlow := streamBits_lt_of_le (d := d) (p := p) hw
  have hhigh := Nat.mod_lt (streamBits d (p + c) k * 2 ^ c) (Nat.two_pow_pos t.bits)
  rw [BitOp.shl_eq_wrap _ ⟨Int.natCast_nonneg c, by lia⟩, Int.toNat_natCast, IntTy.wrap_unsigned hs (_ * 2 ^ c),
    show ((streamBits d (p + c) k : Nat) : Int) * 2 ^ c % 2 ^ t.bits =
      ((streamBits d (p + c) k * 2 ^ c % 2 ^ t.bits : Nat) : Int) by
        rw [Int.natCast_emod, Int.natCast_mul, Int.natCast_pow, pb]
        rfl,
    BitOp.or_nat (Int.natCast_nonneg _) (by lia) (Int.natCast_nonneg _) (by lia), Int.toNat_natCast,
    Int.toNat_natCast, streamBits_trunc _ _ _ _ _ (Nat.le_of_lt hct), streamBits_or _ _ _ _ _ hc]

end Vjl
