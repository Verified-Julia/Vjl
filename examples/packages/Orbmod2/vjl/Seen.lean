/-
Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
SPDX-License-Identifier: AGPL-3.0-only
-/

import Vjl.Proof.Bitwise
import Vjl.Proof.ContractLibrary

namespace Orbmod2.Seen

open Vjl

def marked (seen : List Int) (x : Nat) : Bool :=
  (seen.getD (x / 64) 0).toNat.testBit (x % 64)

def insert (seen : List Int) (x : Nat) : List Int :=
  seen.set (x / 64) ((seen.getD (x / 64) 0).toNat ||| 2 ^ (x % 64) : Nat)

@[simp] theorem length_insert (seen : List Int) (x : Nat) : (insert seen x).length = seen.length :=
  List.length_set ..

theorem marked_insert {seen : List Int} {x : Nat} (fits : x / 64 < seen.length) (z : Nat) :
    marked (insert seen x) z = (decide (z = x) || marked seen z) := by
  by_cases chunk : x / 64 = z / 64
  · have same : x % 64 = z % 64 ↔ z = x := by lia
    simp [marked, insert, List.getD_eq_getElem?_getD, ← chunk, fits, Nat.testBit_two_pow, same, Bool.or_comm]
  · have different : z ≠ x := by intro h; exact chunk (h ▸ rfl)
    simp [marked, insert, List.getD_eq_getElem?_getD, List.getElem?_set_ne chunk, different]

theorem test_mask (w j : Nat) : w &&& 2 ^ j = if w.testBit j then 2 ^ j else 0 := by
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases same : j = i
  · subst i
    cases h : w.testBit j <;> simp [h]
  · cases w.testBit j <;> simp [same]

theorem word_lt {w : Int} (h : IntTy.u64.InRange w) : w.toNat < 2 ^ 64 := by
  have hi := h.2
  change w ≤ 2 ^ 64 - 1 at hi
  lia

theorem unsigned_of_range {w : Int} (h : IntTy.u64.InRange w) : unsignedOf .u64 w = w.toNat := by
  have read : ((IntTy.u64.word w).toNat : Int) = w := IntTy.readWord_word_of_range h
  simpa only [Int.toNat_natCast, IntTy.word_toNat] using congrArg Int.toNat read

theorem word_range {v : Nat} (h : v < 2 ^ 64) : IntTy.u64.InRange (v : Int) := by
  change 0 ≤ (v : Int) ∧ (v : Int) ≤ 2 ^ 64 - 1
  lia

theorem word_and {a b : Int} (ha : IntTy.u64.InRange a) (hb : IntTy.u64.InRange b) :
    IntTy.u64.wrap (BitOp.apply .u64 .and a b) = ((a.toNat &&& b.toNat : Nat) : Int) := by
  simp only [BitOp.apply, unsigned_of_range ha, unsigned_of_range hb]
  exact IntTy.wrap_eq_self (word_range (Nat.and_lt_two_pow _ (word_lt hb)))

theorem word_or {a b : Int} (ha : IntTy.u64.InRange a) (hb : IntTy.u64.InRange b) :
    IntTy.u64.wrap (BitOp.apply .u64 .or a b) = ((a.toNat ||| b.toNat : Nat) : Int) := by
  simp only [BitOp.apply, unsigned_of_range ha, unsigned_of_range hb]
  exact IntTy.wrap_eq_self (word_range (Nat.or_lt_two_pow (word_lt ha) (word_lt hb)))

theorem chunk_index {x : Int} (hx : IntTy.u64.InRange x) :
    IntTy.u64.wrap (BitOp.apply .u64 .lshr x (IntTy.u64.wrap 6)) = x / 64 := by
  rw [show IntTy.u64.wrap 6 = 6 by decide]
  change IntTy.u64.wrap (if 0 ≤ (6 : Int) ∧ (6 : Int) < 64 then (↑(unsignedOf .u64 x / 64) : Int) else 0) = _
  rw [if_pos (by decide), unsigned_of_range hx, IntTy.wrap_eq_self (word_range (Nat.lt_of_le_of_lt (Nat.div_le_self _ 64) (word_lt hx)))]
  rw [Int.natCast_ediv, Int.toNat_of_nonneg hx.1]
  rfl

theorem mask_range (x : Int) : IntTy.u64.InRange ((2 ^ (x.toNat % 64) : Nat) : Int) :=
  word_range (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide)))

theorem one_mask {x : Int} (hx : IntTy.u64.InRange x) :
    IntTy.u64.wrap (BitOp.apply .u64 .shl 1 (IntTy.u64.wrap (BitOp.apply .u64 .and x 63))) =
      ((2 ^ (x.toNat % 64) : Nat) : Int) := by
  rw [word_and hx (by decide)]
  rw [show (63 : Int).toNat = 2^6 - 1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  rw [show (2^6 : Nat) = 64 by decide]
  change IntTy.u64.wrap (if 0 ≤ (↑(x.toNat % 64) : Int) ∧ (↑(x.toNat % 64) : Int) < 64 then _ else 0) = _
  rw [if_pos (by lia)]
  simpa only [Int.toNat_natCast, Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl, Int.one_mul] using
    IntTy.wrap_eq_self (mask_range x)

abbrev Words (seen : List Int) := ∀ w ∈ seen, IntTy.u64.InRange w

theorem lookup (seen : List Int) {x : Int} (hx : 0 ≤ x) :
    seen⟦x / 64 + 1⟧ = seen.getD (x.toNat / 64) 0 := by
  unfold idx
  congr 1
  lia

theorem lookup_range {seen : List Int} (words : Words seen) {x : Int} (lo : 0 ≤ x)
    (hi : x < 64 * seen.length) : IntTy.u64.InRange seen⟦x / 64 + 1⟧ :=
  inRange_idx words (by lia) (by lia)

theorem inserted_words {seen : List Int} (words : Words seen) (x : Nat) (fits : x / 64 < seen.length) :
    Words (insert seen x) := by
  apply forall_mem_set words
  have w : IntTy.u64.InRange (seen.getD (x / 64) 0) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem fits]
    exact words _ (List.getElem_mem fits)
  exact word_range (Nat.or_lt_two_pow (word_lt w) (Nat.pow_lt_pow_right (by decide) (Nat.mod_lt _ (by decide))))

theorem masked_nonzero {seen : List Int} (words : Words seen) {x : Int} (lo : 0 ≤ x)
    (hi : x < 64 * seen.length) :
    IntTy.u64.wrap (BitOp.apply .u64 .and seen⟦x / 64 + 1⟧ ((2 ^ (x.toNat % 64) : Nat) : Int)) ≠ 0 ↔
      marked seen x.toNat = true := by
  rw [word_and (lookup_range words lo hi) (mask_range x), lookup seen lo]
  simp only [Int.toNat_natCast, test_mask, marked]
  split <;> simp_all
  exact Int.ne_of_gt (Int.pow_pos (by decide))

theorem store_insert {seen : List Int} (words : Words seen) {x : Int} (lo : 0 ≤ x)
    (hi : x < 64 * seen.length) :
    seen⟦x / 64 + 1 ↦ IntTy.u64.wrap (BitOp.apply .u64 .or seen⟦x / 64 + 1⟧ ((2 ^ (x.toNat % 64) : Nat) : Int))⟧ =
      insert seen x.toNat := by
  rw [word_or (lookup_range words lo hi) (mask_range x), lookup seen lo, iset_add_one]
  simp only [Int.toNat_natCast, insert]
  congr 1
  lia

theorem parity {w : Int} (hw : 0 ≤ w) (j : Nat) :
    w / 2^j % 2 = 1 ↔ w.toNat.testBit j = true := by
  rw [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq]
  have cast : (↑(w.toNat / 2^j % 2) : Int) = w / 2^j % 2 := by
    simp only [Int.natCast_emod, Int.natCast_ediv, Int.natCast_pow, show ((2 : Nat) : Int) = 2 by rfl, Int.toNat_of_nonneg hw]
  lia

theorem spec_bit {seen : List Int} (words : Words seen) {z : Int} (lo : 0 ≤ z)
    (hi : z < 64 * seen.length) :
    Contract.Library.bit seen⟦1 + z.tdiv 64⟧ (z.fmod 64) = 1 ↔ marked seen z.toNat = true := by
  rw [Int.tdiv_eq_ediv_of_nonneg lo, Int.fmod_eq_emod_of_nonneg _ (by decide), Int.add_comm 1,
    Contract.Library.bit_eq, parity (lookup_range words lo hi).1, lookup seen lo]
  unfold marked
  have offset : (z % 64).toNat = z.toNat % 64 := by lia
  rw [offset]

theorem marked_in_word (seen : List Int) (j : Nat) {b : Nat} (offset : b < 64) :
    marked seen (64*j+b) = (seen.getD j 0).toNat.testBit b := by
  simp only [marked, show (64*j + b) / 64 = j by lia, show (64*j + b) % 64 = b by lia]

theorem cell_range {seen : List Int} (words : Words seen) {j : Nat} (hj : j < seen.length) :
    IntTy.u64.InRange (seen.getD j 0) := by
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
  exact words _ (List.getElem_mem hj)

theorem word_eq_mask {seen : List Int} (words : Words seen) {j used : Nat} (hj : j < seen.length)
    (width : used ≤ 64) (bits : ∀ b < 64, marked seen (64*j+b) = decide (b < used)) :
    seen.getD j 0 = ((2^used - 1 : Nat) : Int) := by
  have hw := cell_range words hj
  have equal : (seen.getD j 0).toNat = 2^used - 1 := by
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_two_pow_sub_one]
    by_cases inWord : b < 64
    · simpa only [marked_in_word seen j inWord] using bits b inWord
    · have large := Nat.pow_le_pow_right (by decide : 0 < 2) (by lia : 64 ≤ b)
      rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (word_lt hw) large), decide_eq_false (by lia)]
  rw [← equal, Int.toNat_of_nonneg hw.1]

theorem full_word {seen : List Int} (words : Words seen) {j : Nat} (hj : j < seen.length) :
    seen.getD j 0 = IntTy.u64.max ↔ ∀ b < 64, marked seen (64*j+b) = true := by
  constructor
  · intro full b inWord
    rw [marked_in_word seen j inWord, full]
    change (2^64 - 1 : Nat).testBit b = true
    simpa [inWord] using (Nat.testBit_two_pow_sub_one 64 b)
  · intro allBits
    change seen.getD j 0 = ((2^64 - 1 : Nat) : Int)
    exact word_eq_mask words hj (Nat.le_refl 64) fun b hb => by rw [allBits b hb, decide_eq_true hb]

private theorem trailing_bits (k w : Nat) :
    trailingIn k w ≤ k ∧ (∀ b < trailingIn k w, w.testBit b = false) ∧
      (trailingIn k w < k → w.testBit (trailingIn k w) = true) := by
  induction k generalizing w with
  | zero => simp [trailingIn]
  | succ k ih =>
    rw [trailingIn]
    split
    · rename_i odd
      simp [odd]
    · rename_i even
      obtain ⟨le, lower, first⟩ := ih (w / 2)
      refine ⟨by lia, ?_, ?_⟩
      · intro b hb
        cases b with
        | zero => simp [even]
        | succ b => rw [Nat.testBit_succ]; exact lower _ (by lia)
      · intro inside
        rw [Nat.add_comm, Nat.testBit_succ]
        exact first (by lia)

def firstClear (w : Nat) : Nat := trailingIn 64 (2^64 - (w+1))

theorem first_clear {w : Nat} (width : w < 2^64) (notFull : w ≠ 2^64 - 1) :
    firstClear w < 64 ∧ w.testBit (firstClear w) = false ∧ ∀ b < firstClear w, w.testBit b = true := by
  obtain ⟨stop, lower, atStop⟩ := trailing_bits 64 (2^64 - (w+1))
  change firstClear w ≤ 64 at stop
  change ∀ b < firstClear w, _ at lower
  change firstClear w < 64 → _ at atStop
  have previous (b : Nat) (hb : b < firstClear w) : w.testBit b = true := by
    have clear := lower b hb
    rw [Nat.testBit_two_pow_sub_succ width b, decide_eq_true (by lia), Bool.true_and] at clear
    cases h : w.testBit b <;> simp_all
  have inside : firstClear w < 64 := by
    apply Classical.byContradiction
    intro fail
    apply notFull
    apply Nat.eq_of_testBit_eq
    intro b
    rw [Nat.testBit_two_pow_sub_one]
    by_cases hb : b < 64
    · simp [previous b (by lia), hb]
    · have upper := Nat.pow_le_pow_right (by decide : 0 < 2) (by lia : 64 ≤ b)
      simp [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le width upper), hb]
  refine ⟨inside, ?_, previous⟩
  have hit : (2^64 - (w+1)).testBit (firstClear w) = true := atStop inside
  rw [Nat.testBit_two_pow_sub_succ width, decide_eq_true inside, Bool.true_and] at hit
  cases h : w.testBit (firstClear w) <;> simp_all

theorem extend_prefix {seen : List Int} {start count : Nat}
    (before : ∀ z < start, marked seen z = true)
    (here : ∀ b < count, marked seen (start + b) = true) :
    ∀ z < start + count, marked seen z = true := by
  intro z hz
  by_cases earlier : z < start
  · exact before z earlier
  · simpa only [show start + (z - start) = z by lia] using here (z-start) (by lia)

theorem beyond_prefix {seen : List Int} {stop z : Nat}
    (before : ∀ k < stop, marked seen k = true) (missing : marked seen z = false) : stop ≤ z := by
  by_cases earlier : z < stop
  · exact absurd (before z earlier) (by simp [missing])
  · lia

def selected (seen : List Int) (i : Int) : Nat := 64*(i-1).toNat + firstClear seen⟦i⟧.toNat

theorem skip_full {seen : List Int} (words : Words seen) {i : Int}
    (lo : 1 ≤ i) (hi : i ≤ seen.length) (full : seen⟦i⟧ = IntTy.u64.max)
    (before : ∀ z < 64*(i-1).toNat, marked seen z = true) :
    ∀ z < 64*i.toNat, marked seen z = true := by
  have cell := (full_word words (j := (i-1).toNat) (by lia)).mp full
  have eq : 64 * (i-1).toNat + 64 = 64 * i.toNat := by lia
  simpa only [eq] using extend_prefix before cell

theorem select_first {seen : List Int} (words : Words seen) {i : Int}
    (lo : 1 ≤ i) (hi : i ≤ seen.length) (nonfull : seen⟦i⟧ ≠ IntTy.u64.max)
    (before : ∀ z < 64*(i-1).toNat, marked seen z = true) :
    selected seen i < 64 * seen.length ∧ marked seen (selected seen i) = false ∧
      ∀ z < selected seen i, marked seen z = true := by
  have hw := inRange_idx words lo hi
  have notFull : seen⟦i⟧.toNat ≠ 2^64 - 1 := by
    intro eq
    apply nonfull
    change seen⟦i⟧ = 2^64 - 1
    have nonneg := hw.1
    lia
  obtain ⟨stop, missing, visited⟩ := first_clear (word_lt hw) notFull
  unfold selected
  refine ⟨by lia, (marked_in_word seen (i-1).toNat stop).trans missing, extend_prefix before ?_⟩
  intro b hb
  exact (marked_in_word seen (i-1).toNat (by lia)).trans (visited b hb)

private theorem complement {w : Int} (h : IntTy.u64.InRange w) :
    IntTy.u64.wrap (BitFn.apply .u64 .not w) = ((2^64 - (w.toNat+1) : Nat) : Int) := by
  have hi := word_lt h
  have lo : 0 ≤ w := h.1
  change ((-w - 1 - 0) % (2^64 : Int) + 0) = _
  rw [Int.sub_zero, Int.add_zero, show -w-1 = (2^64-(w+1)) - (2^64 : Int) by lia,
    Int.sub_emod_right, Int.emod_eq_of_lt (by lia) (by lia)]
  lia

theorem machine_trailing {w : Int} (h : IntTy.u64.InRange w) :
    IntTy.u64.wrap (IntTy.i64.wrap
      (IntTy.u64.wrap (BitFn.apply .u64 .trailing (IntTy.u64.wrap (BitFn.apply .u64 .not w))))) =
    (firstClear w.toNat : Int) := by
  rw [BitFn.trailing_word, IntTy.word_toNat, complement h, unsigned_of_range (word_range (by
    have := word_lt h
    lia)), Int.toNat_natCast]
  have cap := (trailing_bits 64 (2^64 - (w.toNat+1))).1
  change firstClear w.toNat ≤ 64 at cap
  change IntTy.u64.wrap (IntTy.i64.wrap (firstClear w.toNat : Int)) = _
  have signed : IntTy.i64.InRange (firstClear w.toNat : Int) := by
    change -(2^63 : Int) ≤ _ ∧ _ ≤ 2^63-1
    lia
  have unsigned := word_range (show firstClear w.toNat < 2^64 by lia)
  rw [IntTy.wrap_eq_self signed, IntTy.wrap_eq_self unsigned]

theorem machine_selected {seen : List Int} (words : Words seen) {i : Int}
    (lo : 1 ≤ i) (hi : i ≤ seen.length) (fits : selected seen i < 2^64) :
    IntTy.u64.wrap (BitOp.apply .u64 .shl (i-1) (IntTy.u64.wrap 6)) +
      IntTy.u64.wrap (IntTy.i64.wrap (IntTy.u64.wrap
        (BitFn.apply .u64 .trailing (IntTy.u64.wrap (BitFn.apply .u64 .not seen⟦i⟧)))) ) =
      (selected seen i : Int) := by
  rw [machine_trailing (inRange_idx words lo hi), show IntTy.u64.wrap 6 = 6 by decide]
  change IntTy.u64.wrap (if 0 ≤ (6 : Int) ∧ (6 : Int) < 64 then (i-1)*64 else 0) + _ = _
  rw [if_pos (by decide)]
  unfold selected at fits ⊢
  rw [IntTy.wrap_eq_self (by change 0 ≤ (i-1)*64 ∧ _ ≤ 2^64-1; lia)]
  lia

end Orbmod2.Seen
