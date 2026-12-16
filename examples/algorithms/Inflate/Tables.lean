import Inflate.Huffman

open Vjl

namespace Inflate

def lbaseL (i : Int) : Int :=
  if i < 8 then i + 3 else if i = 28 then 258 else (4 + i % 4) * 2 ^ ((i - 4) / 4).toNat + 3

def lextraL (i : Int) : Int := if i < 8 ∨ i = 28 then 0 else (i - 4) / 4

def dbaseL (i : Int) : Int := if i < 4 then i + 1 else (2 + i % 2) * 2 ^ (i / 2 - 1).toNat + 1

def dextraL (i : Int) : Int := if i < 4 then 0 else i / 2 - 1

def litE (s l : Int) : Int :=
  if s < 256 then s * 65536 + l
  else if s = 256 then 512 + l
  else if s < 286 then lbaseL (s - 257) * 65536 + lextraL (s - 257) * 1024 + 256 + l
  else 768 + l

def distE (s l : Int) : Int := if s < 30 then dbaseL s * 65536 + dextraL s * 1024 + l else 768 + l

def clE (s l : Int) : Int := s * 65536 + l

def entryOf (kind s l : Int) : Int := if kind = 0 then litE s l else if kind = 1 then distE s l else clE s l

def tabE (kind : Int) (r : Int × Int) : Int := if r.2 = 0 then 0 else entryOf kind r.1 r.2

abbrev hroom (L : List Int) : Int := Specs.huff_room L

def roomPre (L : List Int) (s : Int) : Int :=
  ((irange 1 s).map (fun k => if 1 ≤ L⟦k⟧ ∧ L⟦k⟧ ≤ 15 then 2 ^ (15 - L⟦k⟧).toNat else 0)).sum

def partialDec (C S : List Int) (t l : Nat) (m : Int) : Int × Int :=
  if (idec C S t 1 (l - 1)).2 ≠ 0 then idec C S t 1 (l - 1)
  else if 0 ≤ codeOf t l - fstC C l ∧ codeOf t l - fstC C l < m then (slotC C S t l, l) else (-1, 0)

theorem roomPre_zero (L : List Int) : roomPre L 0 = 0 := by
  unfold roomPre
  rw [irange_empty (by lia)]
  rfl

theorem roomPre_succ (L : List Int) (s : Int) (h : 0 ≤ s) :
    roomPre L (s + 1) = roomPre L s + (if 1 ≤ L⟦s + 1⟧ ∧ L⟦s + 1⟧ ≤ 15 then 2 ^ (15 - L⟦s + 1⟧).toNat else 0) := by
  unfold roomPre
  rw [sum_irange_snoc _ (by lia)]

theorem roomPre_full (L : List Int) : roomPre L L.length = hroom L := rfl

theorem rank_le (L : List Int) (s n : Int) (h : 0 ≤ s) : hrank L s n ≤ s := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, s = m := ⟨s.toNat, by lia⟩
  induction m with
  | zero => rw [rank_nonpos _ _ _ (by lia)]; simp
  | succ m ih =>
    push_cast
    rw [rank_succ _ _ _ (by lia)]
    have := ih (by lia)
    split <;> lia

def isum (x : Int) : Nat → Int
  | 0 => 0
  | m + 1 => isum x m + (if x = ((m + 1 : Nat) : Int) then 1 else 0)

theorem isum_eq (x : Int) (m : Nat) : isum x m = if 1 ≤ x ∧ x ≤ m then 1 else 0 := by
  induction m with
  | zero => simp only [isum]; rw [if_neg (by lia)]
  | succ m ih =>
    simp only [isum, ih]
    by_cases h1 : 1 ≤ x ∧ x ≤ m
    · rw [if_pos h1, if_neg (by lia), if_pos (by lia)]; rfl
    · rw [if_neg h1]
      by_cases h2 : x = ((m + 1 : Nat) : Int)
      · rw [if_pos h2, if_pos (by lia)]; rfl
      · rw [if_neg h2, if_neg (by lia)]; rfl

def rsum (L : List Int) (s : Int) : Nat → Int
  | 0 => 0
  | m + 1 => rsum L s m + hrank L s ((m + 1 : Nat) : Int)

theorem rsum_nonneg (L : List Int) (s : Int) (m : Nat) : 0 ≤ rsum L s m := by
  induction m with
  | zero => simp [rsum]
  | succ m ih => simp only [rsum]; have := rank_nonneg L s ((m + 1 : Nat) : Int); lia

theorem rsum_mono (L : List Int) (s : Int) (a b : Nat) (h : a ≤ b) : rsum L s a ≤ rsum L s b := by
  induction b with
  | zero => rw [show a = 0 by lia]
  | succ b ih =>
    by_cases hab : a = b + 1
    · rw [hab]
    · simp only [rsum]; have := ih (by lia); have := rank_nonneg L s ((b + 1 : Nat) : Int); lia

theorem rsum_succ (L : List Int) (s : Int) (h : 0 ≤ s) (m : Nat) :
    rsum L (s + 1) m = rsum L s m + (if s < L.length then isum L⟦s + 1⟧ m else 0) := by
  induction m with
  | zero => simp only [rsum, isum]; split <;> rfl
  | succ m ih =>
    simp only [rsum, isum, ih, rank_succ _ _ _ h]
    by_cases hs : s < L.length
    · simp only [hs, true_and, if_true]
      by_cases he : L⟦s + 1⟧ = ((m + 1 : Nat) : Int)
      · simp only [he, if_true]; ring
      · simp only [he, if_false]; ring
    · simp only [hs, false_and, if_false]; ring

theorem rsum_le (L : List Int) (s : Int) (h : 0 ≤ s) (m : Nat) : rsum L s m ≤ s := by
  obtain ⟨k, rfl⟩ : ∃ k : Nat, s = k := ⟨s.toNat, by lia⟩
  induction k with
  | zero =>
    induction m with
    | zero => simp [rsum]
    | succ m ih => simp only [rsum]; rw [rank_nonpos _ _ _ (by lia)]; lia
  | succ k ih =>
    push_cast
    rw [rsum_succ _ _ (by lia), isum_eq]
    have := ih (by lia)
    split
    · split <;> lia
    · lia

theorem startC_eq (L C : List Int) (hC : ∀ l, 0 ≤ l → l ≤ 15 → C⟦l + 1⟧ = hcount L l) (l : Nat) (hl : l ≤ 16) :
    startC C l = rsum L L.length (l - 1) := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => rfl
    | 1 => rfl
    | l + 2 =>
      rw [startC, ih (l + 1) (by lia) (by lia), show l + 2 - 1 = l + 1 by lia, rsum, show l + 1 - 1 = l by lia]
      congr 1
      rw [show ((l + 2 : Nat) : Int) = ((l + 1 : Nat) : Int) + 1 by push_cast; ring, hC _ (by lia) (by lia),
        rank_full _ _ _ le_rfl]

theorem startC_succ (C : List Int) (l : Nat) (h : 1 ≤ l) :
    startC C (l + 1) = startC C l + C⟦(l : Int) + 1⟧ := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by lia⟩
  rw [show k + 1 + 1 = k + 2 from rfl, startC]
  push_cast
  ring_nf

theorem i64_wrap_of (x : Int) (h0 : -2 ^ 63 ≤ x) (h : x < 2 ^ 63) : IntTy.i64.wrap x = x := by
  simp only [IntTy.wrap, IntTy.min, IntTy.signed, IntTy.bits, if_true]
  rw [Int.emod_eq_of_lt (by lia) (by lia)]
  ring

theorem shl_i64 (x c : Int) (h0 : 0 ≤ c) (h : c < 64) (hx : 0 ≤ x) (hb : x * 2 ^ c.toNat < 2 ^ 62) :
    IntTy.i64.wrap (BitOp.apply .i64 .shl x c) = x * 2 ^ c.toNat := by
  simp only [BitOp.apply, IntTy.bits]
  rw [if_pos (by constructor <;> lia)]
  have : 0 ≤ x * 2 ^ c.toNat := by positivity
  exact i64_wrap_of _ (by lia) (by lia)

theorem nat_or_add (a b k : Nat) (h : b < 2 ^ k) : a * 2 ^ k ||| b = a * 2 ^ k + b := by
  rw [← Nat.shiftLeft_eq, Nat.shiftLeft_add_eq_or_of_lt h]

theorem or_i64 (x y : Int) (k : Nat) (hx : 0 ≤ x) (hxk : x % 2 ^ k = 0) (hy : 0 ≤ y) (hyk : y < 2 ^ k)
    (hb : x + y < 2 ^ 62) : IntTy.i64.wrap (BitOp.apply .i64 .or x y) = x + y := by
  obtain ⟨a, ha⟩ : ∃ a : Nat, x = (a : Int) * 2 ^ k := ⟨(x / 2 ^ k).toNat, by
    have := Int.ediv_mul_cancel_of_emod_eq_zero hxk
    have : 0 ≤ x / 2 ^ k := Int.ediv_nonneg hx (by positivity)
    rw [Int.toNat_of_nonneg this]; lia⟩
  obtain ⟨b, rfl⟩ : ∃ b : Nat, y = b := ⟨y.toNat, by lia⟩
  have hbk : b < 2 ^ k := by exact_mod_cast hyk
  subst ha
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  have h1 : ((a : Int) * 2 ^ k) % 2 ^ 64 = ((a * 2 ^ k : Nat) : Int) := by
    push_cast; exact Int.emod_eq_of_lt (by positivity) (by lia)
  have h2 : (b : Int) % 2 ^ 64 = (b : Int) := Int.emod_eq_of_lt (by lia) (by lia)
  rw [h1, h2, Int.toNat_natCast, Int.toNat_natCast, nat_or_add _ _ _ hbk]
  push_cast
  exact i64_wrap_of _ (by lia) (by lia)

theorem lbase_bound (i : Int) (h0 : 0 ≤ i) (h : i ≤ 28) : 3 ≤ lbaseL i ∧ lbaseL i ≤ 258 := by
  interval_cases i <;> decide

theorem lextra_bound (i : Int) (h0 : 0 ≤ i) (h : i ≤ 28) : 0 ≤ lextraL i ∧ lextraL i ≤ 5 := by
  interval_cases i <;> decide

theorem dbase_bound (i : Int) (h0 : 0 ≤ i) (h : i ≤ 29) : 1 ≤ dbaseL i ∧ dbaseL i ≤ 24577 := by
  interval_cases i <;> decide

theorem dextra_bound (i : Int) (h0 : 0 ≤ i) (h : i ≤ 29) : 0 ≤ dextraL i ∧ dextraL i ≤ 13 := by
  interval_cases i <;> decide

theorem u8_wrap_of (x : Int) (h0 : 0 ≤ x) (h : x < 256) : IntTy.u8.wrap x = x := by
  simp only [IntTy.wrap, IntTy.min, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false, sub_zero, add_zero]
  exact Int.emod_eq_of_lt h0 (by norm_num; lia)

theorem shl1_i64 (x : Int) (h0 : 0 ≤ x) (h : x ≤ 15) :
    IntTy.i64.wrap (BitOp.apply .i64 .shl 1 (IntTy.u8.wrap x)) = 2 ^ x.toNat := by
  have hp : 2 ^ x.toNat ≤ (2 : Int) ^ 15 := pow_le_pow_right₀ (by norm_num) (by lia)
  rw [u8_wrap_of x h0 (by lia), shl_i64 1 x h0 (by lia) (by norm_num) (by lia), one_mul]

theorem lshr_u64 (x k : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) (hk0 : 0 ≤ k) (hk : k < 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .lshr x k) = ((x.toNat / 2 ^ k.toNat : Nat) : Int) := by
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  rw [if_pos (by constructor <;> lia), Int.emod_eq_of_lt h0 h]
  have : x.toNat / 2 ^ k.toNat ≤ x.toNat := Nat.div_le_self _ _
  exact u64_wrap_of _ (by lia) (by lia)

theorem and1_u64 (y : Nat) (h : y < 2 ^ 64) : IntTy.u64.wrap (BitOp.apply .u64 .and (y : Int) 1) = ((y % 2 : Nat) : Int) := by
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  rw [Int.emod_eq_of_lt (by lia) (by lia), Int.toNat_natCast, show ((1 : Int) % (2 : Int) ^ (64 : Nat)).toNat = 1 by rfl,
    Nat.and_one_is_mod]
  exact u64_wrap_of _ (by lia) (by have := Nat.mod_lt y (show 2 > 0 by lia); lia)

theorem bit_mod (x k : Nat) : x / 2 ^ k % 2 = if x.testBit k then 1 else 0 := by
  rw [Nat.testBit_eq_decide_div_mod_eq]
  rcases Nat.mod_two_eq_zero_or_one (x / 2 ^ k) with h | h <;> simp [h]

theorem slow_code (bb code l : Int) (h0 : 0 ≤ bb) (h : bb < 2 ^ 64) (hl : 1 ≤ l) (hl' : l ≤ 15)
    (hc : code = 2 * codeOf bb.toNat (l.toNat - 1)) :
    IntTy.i64.wrap (BitOp.apply .i64 .or code (IntTy.u64.wrap (BitOp.apply .u64 .and
      (IntTy.u64.wrap (BitOp.apply .u64 .lshr bb (IntTy.u8.wrap (l - 1)))) 1))) = codeOf bb.toNat l.toNat := by
  rw [u8_wrap_of _ (by lia) (by lia), lshr_u64 _ _ h0 h (by lia) (by lia),
    and1_u64 _ (lt_of_le_of_lt (Nat.div_le_self _ _) (by lia))]
  have hb := Nat.mod_lt (bb.toNat / 2 ^ (l - 1).toNat) (show 2 > 0 by lia)
  have hlt := codeOf_lt bb.toNat (l.toNat - 1)
  have hl15 : (2 : Int) ^ (l.toNat - 1) ≤ 2 ^ 14 := pow_le_pow_right₀ (by lia) (by lia)
  have hcn := codeOf_nonneg bb.toNat (l.toNat - 1)
  rw [or_i64 _ _ 1 (by lia) (by lia) (by lia) (by norm_num; lia) (by norm_num; lia), hc,
    show l.toNat = (l.toNat - 1) + 1 by lia, codeOf_succ, show (l - 1).toNat = l.toNat - 1 by lia, bit_mod]
  split <;> simp

theorem idx_bound (S : List Int) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 320) (k : Int) : 0 ≤ S⟦k⟧ ∧ S⟦k⟧ < 320 := by
  unfold idx
  rw [List.getD_eq_getElem?_getD]
  cases h : S[(k - 1).toNat]? with
  | none => simp
  | some x => simpa using hS x (List.mem_of_getElem? h)

theorem idec_val (C S : List Int) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 320) (b n hi : Nat) :
    idec C S b n hi = (-1, 0) ∨
      (0 ≤ (idec C S b n hi).1 ∧ (idec C S b n hi).1 < 320 ∧ n ≤ (idec C S b n hi).2 ∧ (idec C S b n hi).2 ≤ hi) := by
  rw [idec]
  split
  · left; rfl
  · split
    · right; simp only; have := idx_bound S hS (startC C n + (codeOf b n - fstC C n) + 1); unfold slotC; lia
    · rcases idec_val C S hS b (n + 1) hi with h | h
      · left; exact h
      · right; lia
termination_by hi + 1 - n
decreasing_by lia

theorem entry_pos (kind s l : Int) (hs0 : 0 ≤ s) (_hs : s < 320) (hl : 1 ≤ l) : 0 < entryOf kind s l := by
  unfold entryOf litE distE clE
  split
  · split
    · lia
    · split
      · lia
      · split
        · have := lbase_bound (s - 257) (by lia) (by lia)
          have := lextra_bound (s - 257) (by lia) (by lia)
          lia
        · lia
  · split
    · split
      · have := dbase_bound s (by lia) (by lia)
        have := dextra_bound s (by lia) (by lia)
        lia
      · lia
    · lia

theorem tabE_zero_iff (kind : Int) (r : Int × Int)
    (h : r = (-1, 0) ∨ (0 ≤ r.1 ∧ r.1 < 320 ∧ 1 ≤ r.2)) : tabE kind r = 0 ↔ r.2 = 0 := by
  unfold tabE
  rcases h with rfl | ⟨h1, h2, h3⟩
  · simp
  · rw [if_neg (by lia)]
    have := entry_pos kind r.1 r.2 h1 h2 h3
    constructor <;> intro <;> lia

theorem partialDec_val (C S : List Int) (hS : ∀ x ∈ S, 0 ≤ x ∧ x < 320) (t l : Nat) (m : Int) (hl : 1 ≤ l) :
    partialDec C S t l m = (-1, 0) ∨
      (0 ≤ (partialDec C S t l m).1 ∧ (partialDec C S t l m).1 < 320 ∧ 1 ≤ (partialDec C S t l m).2) := by
  unfold partialDec
  split
  · rcases idec_val C S hS t 1 (l - 1) with h | h
    · left; exact h
    · right; lia
  · split
    · right; simp only; have := idx_bound S hS (startC C l + (codeOf t l - fstC C l) + 1); unfold slotC; lia
    · left; rfl

theorem partialDec_zero (C S : List Int) (t l : Nat) (hl : 1 ≤ l) :
    partialDec C S t l 0 = idec C S t 1 (l - 1) := by
  unfold partialDec
  split
  · rfl
  · rw [if_neg (by lia)]
    rcases idec_len C S t 1 (l - 1) with h' | h'
    · rw [h']
    · lia

theorem partialDec_full (C S : List Int) (t l : Nat) (hl : 1 ≤ l) :
    partialDec C S t l (C⟦(l : Int) + 1⟧) = idec C S t 1 l := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by lia⟩
  rw [idec_snoc C S t 1 k le_rfl (by lia)]
  unfold partialDec
  simp only [Nat.add_sub_cancel]
  rfl

theorem partialDec_step (C S : List Int) (t l : Nat) (m : Int) (hl : 1 ≤ l) (hm : 0 ≤ m) :
    partialDec C S t l (m + 1) =
      if (partialDec C S t l m).2 = 0 ∧ codeOf t l - fstC C l = m then (slotC C S t l, (l : Int))
      else partialDec C S t l m := by
  unfold partialDec
  by_cases hf : (idec C S t 1 (l - 1)).2 ≠ 0
  · rw [if_pos hf, if_pos hf, if_neg (by lia)]
  · rw [if_neg hf, if_neg hf]
    by_cases hp : 0 ≤ codeOf t l - fstC C l ∧ codeOf t l - fstC C l < m
    · rw [if_pos (by lia), if_pos hp, if_neg (by simp only; lia)]
    · rw [if_neg hp]
      by_cases he : codeOf t l - fstC C l = m
      · rw [if_pos (by lia), if_pos ⟨rfl, he⟩]
      · rw [if_neg (by lia), if_neg (by simp only; lia)]

theorem and1_i64 (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 62) : IntTy.i64.wrap (BitOp.apply .i64 .and x 1) = x % 2 := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, x = n := ⟨x.toNat, by lia⟩
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  rw [Int.emod_eq_of_lt (by lia) (by lia), Int.toNat_natCast, show ((1 : Int) % (2 : Int) ^ (64 : Nat)).toNat = 1 by rfl,
    Nat.and_one_is_mod]
  have := Nat.mod_lt n (show 2 > 0 by lia)
  rw [i64_wrap_of _ (by lia) (by lia)]
  push_cast
  rfl

theorem rev_step (code r k : Int) (h0 : 0 ≤ code) (h : code < 2 ^ 20) (hk0 : 0 ≤ k) (hk : k < 15)
    (hr : r = codeOf code.toNat k.toNat) :
    IntTy.i64.wrap (BitOp.apply .i64 .or (IntTy.i64.wrap (BitOp.apply .i64 .shl r 1))
      (IntTy.i64.wrap (BitOp.apply .i64 .and (IntTy.i64.wrap (BitOp.apply .i64 .ashr code (IntTy.u8.wrap k))) 1))) =
      codeOf code.toNat (k + 1).toNat := by
  have hlt := codeOf_lt code.toNat k.toNat
  have hp : (2 : Int) ^ k.toNat ≤ 2 ^ 15 := pow_le_pow_right₀ (by lia) (by lia)
  have hcn := codeOf_nonneg code.toNat k.toNat
  have hq : 0 ≤ code / 2 ^ k.toNat := Int.ediv_nonneg h0 (by positivity)
  have hq' : code / 2 ^ k.toNat ≤ code := Int.ediv_le_self _ h0
  rw [u8_wrap_of _ hk0 (by lia), ashr_i64 _ _ h0 (by lia) hk0 (by lia), and1_i64 _ hq (by lia),
    shl_i64 _ _ (by lia) (by lia) (by lia) (by norm_num; lia)]
  have hb : 0 ≤ code / 2 ^ k.toNat % 2 ∧ code / 2 ^ k.toNat % 2 < 2 := ⟨Int.emod_nonneg _ (by lia), Int.emod_lt_of_pos _ (by lia)⟩
  rw [or_i64 _ _ 1 (by lia) (by norm_num) hb.1 (by norm_num; lia) (by norm_num; lia), hr,
    show (k + 1).toNat = k.toNat + 1 by lia, codeOf_succ]
  have e : code / 2 ^ k.toNat % 2 = (((code.toNat / 2 ^ k.toNat % 2 : Nat)) : Int) := by
    rw [show code = ((code.toNat : Nat) : Int) by lia]
    push_cast
    rfl
  rw [e, bit_mod]
  split <;> push_cast <;> ring

theorem startC_nonneg (C : List Int) (hC : ∀ l : Int, 0 ≤ l → l ≤ 15 → 0 ≤ C⟦l + 1⟧ ∧ C⟦l + 1⟧ ≤ 320) (b : Nat)
    (hb : b ≤ 16) : 0 ≤ startC C b := by
  induction b with
  | zero => simp [startC]
  | succ b ih =>
    by_cases hb0 : b = 0
    · subst hb0; simp [startC]
    · rw [startC_succ _ _ (by lia)]
      have := ih (by lia)
      have := hC b (by lia) (by lia)
      lia

theorem startC_le (C : List Int) (hC : ∀ l : Int, 0 ≤ l → l ≤ 15 → 0 ≤ C⟦l + 1⟧ ∧ C⟦l + 1⟧ ≤ 320) (a b : Nat)
    (h : a ≤ b) (hb : b ≤ 16) : 0 ≤ startC C a ∧ startC C a ≤ startC C b := by
  refine ⟨startC_nonneg C hC a (by lia), ?_⟩
  induction b with
  | zero => rw [show a = 0 by lia]
  | succ b ih =>
    by_cases hab : a = b + 1
    · rw [hab]
    · by_cases hb0 : b = 0
      · subst hb0; rw [show a = 0 by lia]; simp [startC]
      · rw [startC_succ _ _ (by lia)]
        have := ih (by lia) (by lia)
        have := hC b (by lia) (by lia)
        lia

theorem fill_iff (C : List Int) (t l : Nat) (code m : Int) (h0 : 0 ≤ code) (hc : code < 2 ^ l)
    (he : code = fstC C l + m) :
    codeOf t l - fstC C l = m ↔ (t : Int) % 2 ^ l = codeOf code.toNat l := by
  have hcN : code.toNat < 2 ^ l := by
    have : ((code.toNat : Nat) : Int) < ((2 ^ l : Nat) : Int) := by push_cast; lia
    exact_mod_cast this
  have key := codeOf_eq_iff t code.toNat l hcN
  have h1 := codeOf_toNat code.toNat l
  have e1 : (codeOf t l - fstC C l = m) ↔ codeOf t l = ((code.toNat : Nat) : Int) := by
    constructor <;> intro <;> lia
  rw [e1, key]
  conv_rhs => rw [← h1]
  norm_cast

theorem u64_mask (k : Nat) (hk : k ≤ 64) : IntTy.u64.wrap ((2 : Int) ^ k - 1) = 2 ^ k - 1 := by
  have hp : (1 : Int) ≤ 2 ^ k := one_le_pow₀ (by lia)
  have hpk : (2 : Int) ^ k ≤ 2 ^ 64 := pow_le_pow_right₀ (by lia) hk
  exact IntTy.wrap_eq_self (by change (0 : Int) ≤ _ ∧ _ ≤ 2 ^ 64 - 1; lia)

theorem and_low_u64 (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) (k : Nat) (hk : k ≤ 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .and x (2 ^ k - 1)) = x % 2 ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, x = n := ⟨x.toNat, by lia⟩
  have hp : (1 : Int) ≤ 2 ^ k := one_le_pow₀ (by lia)
  have hpk : (2 : Int) ^ k ≤ 2 ^ 64 := pow_le_pow_right₀ (by lia) hk
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  rw [Int.emod_eq_of_lt (by lia) (by lia), Int.emod_eq_of_lt (by lia) (by lia), Int.toNat_natCast,
    show ((2 : Int) ^ k - 1).toNat = 2 ^ k - 1 by
      have : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
      lia, Nat.and_two_pow_sub_one_eq_mod]
  have hm : n % 2 ^ k < 2 ^ 64 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by lia) hk)
  rw [u64_wrap_of _ (by lia) (by exact_mod_cast hm)]
  push_cast
  rfl

theorem u32_wrap_of (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 32) : IntTy.u32.wrap x = x := by
  simp only [IntTy.wrap, IntTy.min, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false, sub_zero, add_zero]
  exact Int.emod_eq_of_lt h0 h

theorem lshr_u32 (x k : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 32) (hk0 : 0 ≤ k) (hk : k < 32) :
    IntTy.u32.wrap (BitOp.apply .u32 .lshr x k) = x / 2 ^ k.toNat := by
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  rw [if_pos (by constructor <;> lia), Int.emod_eq_of_lt h0 h]
  have hq : x / 2 ^ k.toNat ≤ x := Int.ediv_le_self _ h0
  have hq0 : 0 ≤ x / 2 ^ k.toNat := Int.ediv_nonneg h0 (by positivity)
  have e : ((x.toNat / 2 ^ k.toNat : Nat) : Int) = x / 2 ^ k.toNat := by
    rw [show x = ((x.toNat : Nat) : Int) by lia]; push_cast; rw [Int.toNat_natCast]
  rw [e, u32_wrap_of _ hq0 (by lia)]

theorem and_low_u32 (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 32) (k : Nat) (hk : k ≤ 32) :
    IntTy.u32.wrap (BitOp.apply .u32 .and x (2 ^ k - 1)) = x % 2 ^ k := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, x = n := ⟨x.toNat, by lia⟩
  have hp : (1 : Int) ≤ 2 ^ k := one_le_pow₀ (by lia)
  have hpk : (2 : Int) ^ k ≤ 2 ^ 32 := pow_le_pow_right₀ (by lia) hk
  simp only [BitOp.apply, unsignedOf, IntTy.bits]
  rw [Int.emod_eq_of_lt (by lia) (by lia), Int.emod_eq_of_lt (by lia) (by lia), Int.toNat_natCast,
    show ((2 : Int) ^ k - 1).toNat = 2 ^ k - 1 by
      have : ((2 ^ k : Nat) : Int) = 2 ^ k := by push_cast; rfl
      lia, Nat.and_two_pow_sub_one_eq_mod]
  have hm : n % 2 ^ k < 2 ^ 32 := lt_of_lt_of_le (Nat.mod_lt _ (by positivity)) (Nat.pow_le_pow_right (by lia) hk)
  rw [u32_wrap_of _ (by lia) (by exact_mod_cast hm)]
  push_cast
  rfl

theorem u64_bounds {x : Int} (h : IntTy.u64.InRange x) : 0 ≤ x ∧ x < 2 ^ 64 := by
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false] at h
  constructor <;> lia

structure CountZero (count : List Int) (l : Int) : Prop where
  size : (count.length : Int) = 16
  low : 0 ≤ l
  high : l ≤ 16
  zero : ∀ k, 0 ≤ k → k < l → count⟦k + 1⟧ = 0

structure CountLoop (lens : List Int) (n : Int) (count : List Int) (s : Int) : Prop where
  size : (count.length : Int) = 16
  low : 0 ≤ s
  high : s ≤ n
  counts : ∀ l, 0 ≤ l → l ≤ 15 → count⟦l + 1⟧ = hrank (lens.take n.toNat) s l

def csum (L : List Int) (l : Int) : Int := ((irange 1 (l - 1)).map (fun k => hcount L k * 2 ^ (15 - k).toNat)).sum

structure RoomLoop (lens : List Int) (n : Int) (count : List Int) (l room : Int) : Prop where
  size : (count.length : Int) = 16
  low : 1 ≤ l
  high : l ≤ 16
  counts : ∀ k, 0 ≤ k → k ≤ 15 → count⟦k + 1⟧ = hcount (lens.take n.toNat) k
  room_eq : room = csum (lens.take n.toNat) l
  room_nonneg : 0 ≤ room
  room_le : room ≤ 16384 * 320 * l

structure OffsInit (count offs : List Int) (l : Int) : Prop where
  size : (offs.length : Int) = 16
  low : 1 ≤ l
  high : l ≤ 15
  offs_eq : ∀ k : Nat, k ≤ l → offs⟦(k : Int) + 1⟧ = startC count k

structure SortLoop (lens : List Int) (n : Int) (count sorted old_sorted offs : List Int) (s : Int) : Prop where
  sorted_len : sorted.length = old_sorted.length
  size : (offs.length : Int) = 16
  low : 0 ≤ s
  high : s ≤ n
  offs_eq : ∀ l : Nat, 1 ≤ l → l ≤ 15 → offs⟦(l : Int) + 1⟧ = startC count l + hrank (lens.take n.toNat) s l
  placed : ∀ l : Nat, 1 ≤ l → l ≤ 15 → ∀ j, 0 ≤ j → j < hrank (lens.take n.toNat) s l →
    ∃ t, 0 ≤ t ∧ t < s ∧ (lens.take n.toNat)⟦t + 1⟧ = l ∧ hrank (lens.take n.toNat) t l = j ∧
      sorted⟦startC count l + j + 1⟧ = t
  symbols : ∀ x ∈ sorted, 0 ≤ x ∧ x < 320

structure TabZero (tab : List Int) (size j tb : Int) : Prop where
  len : (tab.length : Int) = size
  size_eq : size = 2 ^ tb.toNat
  low : 0 ≤ j
  high : j ≤ size
  zero : ∀ t, 0 ≤ t → t < j → tab⟦t + 1⟧ = 0

structure TabOuter (count sorted tab : List Int) (kind tb size code idx l : Int) : Prop where
  len : (tab.length : Int) = size
  size_eq : size = 2 ^ tb.toNat
  low : 1 ≤ l
  high : l ≤ tb + 1
  code_eq : code = fstC count l.toNat
  idx_eq : idx = startC count l.toNat
  tab_eq : ∀ t : Nat, (t : Int) < size → tab⟦(t : Int) + 1⟧ = tabE kind (idec count sorted t 1 (l.toNat - 1))

structure TabMid (count sorted tab : List Int) (kind tb size code idx l c : Int) : Prop where
  len : (tab.length : Int) = size
  size_eq : size = 2 ^ tb.toNat
  low : 1 ≤ l
  high : l ≤ tb
  c_low : 0 ≤ c
  c_high : c ≤ count⟦l + 1⟧
  code_eq : code = fstC count l.toNat + (count⟦l + 1⟧ - c)
  idx_eq : idx = startC count l.toNat + (count⟦l + 1⟧ - c)
  tab_eq : ∀ t : Nat, (t : Int) < size →
    tab⟦(t : Int) + 1⟧ = tabE kind (partialDec count sorted t l.toNat (count⟦l + 1⟧ - c))

structure Reverse (count sorted tab : List Int) (kind tb size code idx l c e r k : Int) : Prop where
  mid : TabMid count sorted tab kind tb size code idx l c
  c_pos : 1 ≤ c
  e_eq : e = entryOf kind sorted⟦idx + 1⟧ l
  code_fits : code < 2 ^ l.toNat
  low : 0 ≤ k
  high : k ≤ l
  rev : r = codeOf code.toNat k.toNat

structure TabFill (count sorted tab : List Int) (kind tb size code idx l c e j : Int) : Prop where
  len : (tab.length : Int) = size
  size_eq : size = 2 ^ tb.toNat
  low : 1 ≤ l
  high : l ≤ tb
  c_low : 1 ≤ c
  c_high : c ≤ count⟦l + 1⟧
  code_eq : code = fstC count l.toNat + (count⟦l + 1⟧ - c)
  idx_eq : idx = startC count l.toNat + (count⟦l + 1⟧ - c)
  e_eq : e = entryOf kind sorted⟦idx + 1⟧ l
  code_fits : code < 2 ^ l.toNat
  j_low : 0 ≤ j
  j_mod : j % 2 ^ l.toNat = codeOf code.toNat l.toNat
  tab_eq : ∀ t : Nat, (t : Int) < size →
    tab⟦(t : Int) + 1⟧ = tabE kind (partialDec count sorted t l.toNat
      (if (t : Int) < j then count⟦l + 1⟧ - c + 1 else count⟦l + 1⟧ - c))

structure SlowLoop (count : List Int) (bb code first idx l : Int) : Prop where
  low : 1 ≤ l
  high : l ≤ 16
  code_eq : code = 2 * codeOf bb.toNat (l.toNat - 1)
  first_eq : first = fstC count l.toNat
  idx_eq : idx = startC count l.toNat
  none : ∀ k : Nat, 1 ≤ k → (k : Int) < l → ¬ HitC count bb.toNat k

structure UsableLoop (lens : List Int) (n room s : Int) : Prop where
  room_lt : room < 32768
  low : 0 ≤ s
  high : s ≤ n
  short : ∀ k, 1 ≤ k → k ≤ s → lens⟦k⟧ ≤ 1

end Inflate
