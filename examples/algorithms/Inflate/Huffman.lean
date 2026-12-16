import Inflate.Bits

open Vjl

namespace Inflate

abbrev hcount (L : List Int) (n : Int) : Int := Specs.huff_count L n

abbrev hfirst (L : List Int) (n : Int) : Int := Specs.huff_first L n

abbrev hrank (L : List Int) (s n : Int) : Int := Specs.huff_rank L s n

abbrev hlen (L : List Int) (s : Int) : Int := Specs.inflate_table L s

abbrev hfind (L : List Int) (n c s : Int) : Int := Specs.huff_find L n c s

theorem hlen_eq (L : List Int) (s : Int) (h0 : 0 ≤ s) (h1 : s < L.length) : hlen L s = L⟦s + 1⟧ := by
  unfold hlen Specs.inflate_table
  rw [if_pos (by lia)]

theorem rank_nonpos (L : List Int) (s n : Int) (h : s ≤ 0) : hrank L s n = 0 := by
  unfold hrank Specs.huff_rank
  rw [sum_irange_zero]
  intro j _ _
  rw [if_neg (by lia)]

theorem rank_full (L : List Int) (s n : Int) (h : L.length ≤ s) : hrank L s n = hcount L n := by
  unfold hrank hcount Specs.huff_rank Specs.huff_count
  congr 1
  apply List.map_congr_left
  intro k hk
  rw [mem_irange] at hk
  simp only [show k ≤ s by lia, true_and]

theorem rank_succ (L : List Int) (s n : Int) (h : 0 ≤ s) :
    hrank L (s + 1) n = hrank L s n + (if s < L.length ∧ L⟦s + 1⟧ = n then 1 else 0) := by
  unfold hrank Specs.huff_rank
  have split : ∀ k : Int, (if k ≤ s + 1 ∧ L⟦k⟧ = n then (1 : Int) else 0) =
      (if k ≤ s ∧ L⟦k⟧ = n then 1 else 0) + (if k = s + 1 ∧ L⟦k⟧ = n then 1 else 0) := by
    intro k
    by_cases h1 : k ≤ s
    · rw [if_neg (show ¬ (k = s + 1 ∧ L⟦k⟧ = n) by lia)]
      by_cases h2 : L⟦k⟧ = n <;> simp [h1, h2, show k ≤ s + 1 by lia]
    · by_cases h3 : k = s + 1
      · subst h3; by_cases h2 : L⟦s + 1⟧ = n <;> simp [h2]
      · rw [if_neg (by lia), if_neg (by lia), if_neg (by lia)]; rfl
  simp only [split]
  rw [List.sum_map_add]
  congr 1
  by_cases hs : s < L.length
  · rw [sum_irange_single _ (k := s + 1) (by lia)]
    · simp [hs]
    · intro j _ _ hj
      rw [if_neg (by lia)]
  · rw [sum_irange_zero]
    · simp [hs]
    · intro j _ _
      rw [if_neg (by lia)]

theorem rank_nonneg (L : List Int) (s n : Int) : 0 ≤ hrank L s n := by
  by_cases h : s ≤ 0
  · rw [rank_nonpos _ _ _ h]
  · obtain ⟨m, rfl⟩ : ∃ m : Nat, s = m := ⟨s.toNat, by lia⟩
    induction m with
    | zero => rw [rank_nonpos _ _ _ (by lia)]
    | succ m ih =>
      push_cast
      rw [rank_succ _ _ _ (by lia)]
      by_cases hm : (m : Int) ≤ 0
      · rw [rank_nonpos _ _ _ hm]; split <;> lia
      · have := ih hm; split <;> lia

theorem rank_mono (L : List Int) (s t n : Int) (h0 : 0 ≤ s) (h : s ≤ t) : hrank L s n ≤ hrank L t n := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, t = s + m := ⟨(t - s).toNat, by lia⟩
  induction m with
  | zero => simp
  | succ m ih =>
    rw [show s + ((m + 1 : Nat) : Int) = (s + m) + 1 by push_cast; ring, rank_succ _ _ _ (by lia)]
    have := ih (by lia)
    split <;> lia

theorem rank_strict (L : List Int) (s t n : Int) (h0 : 0 ≤ s) (h : s < t) (hs : s < L.length)
    (hl : L⟦s + 1⟧ = n) : hrank L s n + 1 ≤ hrank L t n := by
  have h1 := rank_succ L s n h0
  rw [if_pos ⟨hs, hl⟩] at h1
  have h2 := rank_mono L (s + 1) t n (by lia) (by lia)
  lia

theorem rank_lt_count (L : List Int) (s n : Int) (h0 : 0 ≤ s) (hs : s < L.length) (hl : L⟦s + 1⟧ = n) :
    hrank L s n < hcount L n := by
  have := rank_strict L s L.length n h0 hs hs hl
  rw [rank_full _ _ _ le_rfl] at this
  lia

theorem find_step (L : List Int) (n c s : Int) :
    hfind L n c s = if s < 0 ∨ s ≥ L.length then -1
      else if hlen L s = n ∧ Specs.huff_code L s = c then s else hfind L n c (s + 1) := by
  unfold hfind
  rw [Specs.huff_find]

def Hit (L : List Int) (n c u : Int) : Prop := L⟦u + 1⟧ = n ∧ hrank L u n = c - hfirst L n

theorem match_iff (L : List Int) (n c u : Int) (h0 : 0 ≤ u) (h1 : u < L.length) :
    (hlen L u = n ∧ Specs.huff_code L u = c) ↔ Hit L n c u := by
  unfold Hit
  rw [Specs.huff_code, ← hlen, hlen_eq _ _ h0 h1]
  constructor
  · rintro ⟨rfl, h⟩; exact ⟨rfl, by unfold hrank hfirst; lia⟩
  · rintro ⟨rfl, h⟩; exact ⟨rfl, by unfold hrank hfirst at *; lia⟩

theorem find_first (L : List Int) (n c s t : Int) (h0 : 0 ≤ s) (hst : s ≤ t) (ht : t < L.length)
    (hit : Hit L n c t) (none : ∀ u, s ≤ u → u < t → ¬ Hit L n c u) : hfind L n c s = t := by
  obtain ⟨m, rfl⟩ : ∃ m : Nat, t = s + m := ⟨(t - s).toNat, by lia⟩
  induction m generalizing s with
  | zero =>
    rw [find_step, if_neg (by lia), if_pos ((match_iff _ _ _ _ (by lia) (by lia)).2 (by simpa using hit))]
    simp
  | succ m ih =>
    rw [find_step, if_neg (by lia), if_neg (fun h => none s le_rfl (by lia) ((match_iff _ _ _ _ h0 (by lia)).1 h))]
    rw [show s + ((m + 1 : Nat) : Int) = (s + 1) + m by push_cast; ring] at *
    exact ih (s + 1) (by lia) (by lia) ht hit (fun u h1 h2 => none u (by lia) h2)

theorem find_none (L : List Int) (n c s : Int) (h0 : 0 ≤ s) (none : ∀ u, s ≤ u → u < L.length → ¬ Hit L n c u) :
    hfind L n c s = -1 := by
  by_cases hs : s ≥ L.length
  · rw [find_step, if_pos (Or.inr hs)]
  obtain ⟨m, hm⟩ : ∃ m : Nat, (L.length : Int) = s + m := ⟨(L.length - s).toNat, by lia⟩
  induction m generalizing s with
  | zero => lia
  | succ m ih =>
    rw [find_step, if_neg (by lia), if_neg (fun h => none s le_rfl (by lia) ((match_iff _ _ _ _ h0 (by lia)).1 h))]
    by_cases hs' : s + 1 ≥ L.length
    · rw [find_step, if_pos (Or.inr hs')]
    · exact ih (s + 1) (by lia) (fun u h1 h2 => none u (by lia) h2) hs' (by push_cast at hm; lia)

def Covers (L : List Int) (n : Int) (pick : Int → Int) : Prop :=
  ∀ j, 0 ≤ j → j < hcount L n → 0 ≤ pick j ∧ pick j < L.length ∧ L⟦pick j + 1⟧ = n ∧ hrank L (pick j) n = j

theorem find_covered (L : List Int) (n c : Int) (pick : Int → Int) (cov : Covers L n pick) :
    hfind L n c 0 = if 0 ≤ c - hfirst L n ∧ c - hfirst L n < hcount L n then pick (c - hfirst L n) else -1 := by
  split
  next h =>
    obtain ⟨t0, t1, t2, t3⟩ := cov _ h.1 h.2
    apply find_first L n c 0 _ le_rfl t0 t1 ⟨t2, t3⟩
    intro u hu1 hu2 ⟨u1, u2⟩
    have := rank_strict L u (pick (c - hfirst L n)) n hu1 hu2 (by lia) u1
    lia
  next h =>
    apply find_none L n c 0 le_rfl
    intro u hu1 hu2 ⟨u1, u2⟩
    have := rank_lt_count L u n hu1 hu2 u1
    have := rank_nonneg L u n
    lia

def codeOf (b : Nat) : Nat → Int
  | 0 => 0
  | n + 1 => 2 * codeOf b n + (if b.testBit n then 1 else 0)

theorem codeOf_nonneg (b n : Nat) : 0 ≤ codeOf b n := by
  induction n with
  | zero => simp [codeOf]
  | succ n ih => simp only [codeOf]; split <;> lia

theorem codeOf_lt (b n : Nat) : codeOf b n < 2 ^ n := by
  induction n with
  | zero => simp [codeOf]
  | succ n ih => simp only [codeOf, pow_succ]; split <;> lia

theorem codeOf_mod (b n k : Nat) (h : n ≤ k) : codeOf (b % 2 ^ k) n = codeOf b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [codeOf, ih (by lia), Nat.testBit_mod_two_pow, show n < k by lia, decide_true, Bool.true_and]

abbrev codeBits (d : List Int) (p n : Int) : Int := Specs.inflate_code_bits d p n

theorem codeBits_eq (d : List Int) (p : Int) (w n : Nat) (h : n ≤ w) : codeBits d p n = codeOf (streamBits d p w) n := by
  induction n with
  | zero =>
    unfold codeBits
    rw [Specs.inflate_code_bits, if_pos (by lia)]
    rfl
  | succ n ih =>
    unfold codeBits at *
    rw [Specs.inflate_code_bits, if_neg (by lia), show ((n + 1 : Nat) : Int) - 1 = n by lia,
      ih (by lia), ← bit, bit_eq]
    simp only [codeOf, testBit_streamBits, show n < w by lia, decide_true, Bool.true_and]
    rw [show p + ((n + 1 : Nat) : Int) - 1 = p + n by push_cast; ring]

def sdec (L : List Int) (b : Nat) (n : Nat) : Int × Int :=
  if 15 < n then (-1, 0)
  else if 0 ≤ hfind L n (codeOf b n) 0 then (hfind L n (codeOf b n) 0, n)
  else sdec L b (n + 1)
termination_by 16 - n

theorem sdec_len (L : List Int) (b : Nat) (n : Nat) :
    sdec L b n = (-1, 0) ∨ (n ≤ (sdec L b n).2 ∧ (sdec L b n).2 ≤ 15) := by
  rw [sdec]
  split
  · left; rfl
  · split
    · right; simp only; lia
    · rcases sdec_len L b (n + 1) with h | h
      · left; exact h
      · right; lia
termination_by 16 - n
decreasing_by lia

abbrev hdecode (d : List Int) (p : Int) (L : List Int) (n : Int) : Int × Int :=
  Specs.huff_decode d p L n

theorem hdecode_eq (d : List Int) (p : Int) (L : List Int) (w : Nat) (hw : 15 ≤ w) (hp : 0 ≤ p) (n : Nat)
    (hn : 1 ≤ n) :
    hdecode d p L n = if p + (sdec L (streamBits d p w) n).2 ≤ 8 * d.length then sdec L (streamBits d p w) n
      else (-1, 0) := by
  unfold hdecode
  rw [Specs.huff_decode]
  by_cases h15 : 15 < n
  · rw [if_pos (Or.inr (Or.inl (by lia))), sdec, if_pos h15]
    simp
  have hs : Specs.huff_symbol d p L n = hfind L n (codeOf (streamBits d p w) n) 0 := by
    unfold Specs.huff_symbol hfind
    rw [← codeBits, codeBits_eq d p w n (by lia)]
  rw [hs]
  by_cases hf : p + n ≤ 8 * d.length
  · rw [if_neg (by simp only [Specs.inflate_fits]; lia)]
    split
    · have e : sdec L (streamBits d p w) n = (hfind L n (codeOf (streamBits d p w) n) 0, (n : Int)) := by
        rw [sdec, if_neg h15, if_pos (by lia)]
      rw [e]
      simp only
      rw [if_pos hf]
    · have e : sdec L (streamBits d p w) n = sdec L (streamBits d p w) (n + 1) := by
        rw [sdec, if_neg h15, if_neg (by lia)]
      rw [show (n : Int) + 1 = ((n + 1 : Nat) : Int) by push_cast; ring, e]
      change hdecode d p L ((n + 1 : Nat) : Int) = _
      rw [hdecode_eq d p L w hw hp (n + 1) (by lia)]
  · rw [if_pos (Or.inr (Or.inr (by simp only [Specs.inflate_fits]; lia)))]
    rcases sdec_len L (streamBits d p w) n with h | h
    · rw [h]; simp
    · rw [if_neg (by lia)]
termination_by 16 - n
decreasing_by lia

def fstC (C : List Int) : Nat → Int
  | 0 => 0
  | 1 => 0
  | l + 2 => 2 * (fstC C (l + 1) + C⟦((l + 2 : Nat) : Int)⟧)

def startC (C : List Int) : Nat → Int
  | 0 => 0
  | 1 => 0
  | l + 2 => startC C (l + 1) + C⟦((l + 2 : Nat) : Int)⟧

def HitC (C : List Int) (b l : Nat) : Prop :=
  0 ≤ codeOf b l - fstC C l ∧ codeOf b l - fstC C l < C⟦(l : Int) + 1⟧

instance (C : List Int) (b l : Nat) : Decidable (HitC C b l) := by unfold HitC; infer_instance

def slotC (C S : List Int) (b l : Nat) : Int := S⟦startC C l + (codeOf b l - fstC C l) + 1⟧

def idec (C S : List Int) (b : Nat) (n hi : Nat) : Int × Int :=
  if hi < n then (-1, 0) else if HitC C b n then (slotC C S b n, n) else idec C S b (n + 1) hi
termination_by hi + 1 - n

structure Canon (L C S : List Int) : Prop where
  count : ∀ l : Nat, 1 ≤ l → l ≤ 15 → C⟦(l : Int) + 1⟧ = hcount L l
  cover : ∀ l : Nat, 1 ≤ l → l ≤ 15 → Covers L l (fun j => S⟦startC C l + j + 1⟧)

theorem hfirst_step (L : List Int) (l : Nat) :
    hfirst L ((l + 2 : Nat) : Int) = 2 * (hfirst L ((l + 1 : Nat) : Int) + hcount L ((l + 1 : Nat) : Int)) := by
  unfold hfirst hcount
  rw [Specs.huff_first, if_neg (by lia)]
  congr 3 <;> push_cast <;> ring

theorem fstC_eq (L C S : List Int) (h : Canon L C S) (l : Nat) (hl : l ≤ 15) : fstC C l = hfirst L l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 =>
      unfold hfirst; rw [Specs.huff_first, if_pos (by lia)]; try rfl
    | 1 =>
      unfold hfirst; rw [Specs.huff_first, if_pos (by lia)]; try rfl
    | l + 2 =>
      rw [fstC, hfirst_step, ih (l + 1) (by lia) (by lia), ← h.count (l + 1) (by lia) (by lia)]
      congr 3

theorem idec_eq (L C S : List Int) (h : Canon L C S) (b : Nat) (n : Nat) (hn : 1 ≤ n) :
    idec C S b n 15 = sdec L b n := by
  rw [idec, sdec]
  by_cases h15 : 15 < n
  · rw [if_pos h15, if_pos h15]
  rw [if_neg h15, if_neg h15]
  have hf := find_covered L n (codeOf b n) _ (h.cover n hn (by lia))
  rw [← fstC_eq L C S h n (by lia), ← h.count n hn (by lia)] at hf
  by_cases hit : HitC C b n
  · have hit' := hit
    unfold HitC at hit'
    rw [if_pos hit, hf, if_pos hit']
    have := (h.cover n hn (by lia)) (codeOf b n - fstC C n) hit.1 (by rw [← h.count n hn (by lia)]; exact hit.2)
    rw [if_pos (by lia)]
    rfl
  · have hit' := hit
    unfold HitC at hit'
    rw [if_neg hit, hf, if_neg hit', if_neg (by lia)]
    exact idec_eq L C S h b (n + 1) (by lia)
termination_by 16 - n
decreasing_by lia

theorem idec_mod (C S : List Int) (b : Nat) (n hi k : Nat) (hk : hi ≤ k) :
    idec C S (b % 2 ^ k) n hi = idec C S b n hi := by
  conv_lhs => rw [idec]
  conv_rhs => rw [idec]
  by_cases h : hi < n
  · rw [if_pos h, if_pos h]
  · rw [if_neg h, if_neg h]
    have e : HitC C (b % 2 ^ k) n ↔ HitC C b n := by unfold HitC; rw [codeOf_mod _ _ _ (by lia)]
    by_cases hit : HitC C b n
    · rw [if_pos (e.2 hit), if_pos hit]
      unfold slotC
      rw [codeOf_mod _ _ _ (by lia)]
    · rw [if_neg (fun x => hit (e.1 x)), if_neg hit, idec_mod C S b (n + 1) hi k hk]
termination_by hi + 1 - n
decreasing_by lia

theorem idec_extend (C S : List Int) (b : Nat) (n hi hi' : Nat) (h : hi ≤ hi') (found : (idec C S b n hi).2 ≠ 0) :
    idec C S b n hi' = idec C S b n hi := by
  rw [idec] at found
  conv_lhs => rw [idec]
  conv_rhs => rw [idec]
  by_cases h1 : hi < n
  · rw [if_pos h1] at found; exact absurd rfl found
  rw [if_neg h1] at found ⊢
  rw [if_neg (by lia)]
  by_cases hit : HitC C b n
  · rw [if_pos hit, if_pos hit]
  · rw [if_neg hit] at found ⊢
    rw [if_neg hit]
    exact idec_extend C S b (n + 1) hi hi' h found
termination_by hi + 1 - n
decreasing_by lia

theorem idec_len (C S : List Int) (b : Nat) (n hi : Nat) :
    idec C S b n hi = (-1, 0) ∨ (n ≤ (idec C S b n hi).2 ∧ (idec C S b n hi).2 ≤ hi) := by
  rw [idec]
  split
  · left; rfl
  · split
    · right; simp only; lia
    · rcases idec_len C S b (n + 1) hi with h | h
      · left; exact h
      · right; lia
termination_by hi + 1 - n
decreasing_by lia

theorem fstC_succ (C : List Int) (l : Nat) (h : 1 ≤ l) :
    fstC C (l + 1) = 2 * (fstC C l + C⟦(l : Int) + 1⟧) := by
  obtain ⟨k, rfl⟩ : ∃ k, l = k + 1 := ⟨l - 1, by lia⟩
  rw [show k + 1 + 1 = k + 2 from rfl, fstC]
  push_cast
  ring_nf

theorem codeOf_succ (b n : Nat) : codeOf b (n + 1) = 2 * codeOf b n + (if b.testBit n then 1 else 0) := rfl

theorem nohit_nonneg (C : List Int) (b l : Nat) (hl : 1 ≤ l) (none : ∀ k : Nat, 1 ≤ k → k < l → ¬ HitC C b k) :
    0 ≤ codeOf b l - fstC C l := by
  induction l with
  | zero => lia
  | succ l ih =>
    by_cases h0 : l = 0
    · subst h0
      have := codeOf_nonneg b 1
      simp only [Nat.zero_add, fstC]
      lia
    · have ih' := ih (by lia) (fun k h1 h2 => none k h1 (by lia))
      have nh := none l (by lia) (by lia)
      unfold HitC at nh
      rw [codeOf_succ, fstC_succ _ _ (by lia)]
      split <;> lia

theorem idec_skip (C S : List Int) (b : Nat) (n m hi : Nat) (h : n ≤ m) (hm : m ≤ hi + 1)
    (none : ∀ k : Nat, n ≤ k → k < m → ¬ HitC C b k) : idec C S b n hi = idec C S b m hi := by
  obtain ⟨d, rfl⟩ : ∃ d, m = n + d := ⟨m - n, by lia⟩
  induction d generalizing n with
  | zero => rfl
  | succ d ih =>
    conv_lhs => rw [idec, if_neg (by lia), if_neg (none n le_rfl (by lia))]
    rw [show n + (d + 1) = (n + 1) + d by lia]
    exact ih (n + 1) (by lia) (by lia) (fun k h1 h2 => none k (by lia) (by lia))

theorem fstC_bound (C : List Int) (hC : ∀ l : Int, 0 ≤ l → l ≤ 15 → 0 ≤ C⟦l + 1⟧ ∧ C⟦l + 1⟧ ≤ 320)
    (l : Nat) (hl : l ≤ 16) : 0 ≤ fstC C l ∧ fstC C l + 640 ≤ 640 * 2 ^ l := by
  induction l using Nat.strong_induction_on with
  | _ l ih =>
    match l with
    | 0 => simp [fstC]
    | 1 => simp [fstC]
    | l + 2 =>
      have := ih (l + 1) (by lia) (by lia)
      have hc := hC ((l + 1 : Nat) : Int) (by lia) (by lia)
      rw [show ((l + 1 : Nat) : Int) + 1 = ((l + 2 : Nat) : Int) by push_cast; ring] at hc
      rw [fstC, pow_succ]
      constructor <;> lia

theorem codeOf_toNat (b n : Nat) : ((codeOf b n).toNat : Int) = codeOf b n := by
  have := codeOf_nonneg b n; lia

theorem testBit_codeOf (b l i : Nat) : (codeOf b l).toNat.testBit i = (decide (i < l) && b.testBit (l - 1 - i)) := by
  induction l generalizing i with
  | zero =>
    simp only [codeOf, Int.toNat_zero, Nat.zero_testBit, Nat.not_lt_zero, decide_false, Bool.false_and]
  | succ l ih =>
    have e : (codeOf b (l + 1)).toNat = Nat.bit (b.testBit l) (codeOf b l).toNat := by
      rw [codeOf_succ]
      have := codeOf_nonneg b l
      cases b.testBit l <;> simp [Nat.bit] <;> lia
    rw [e]
    cases i with
    | zero => simp
    | succ i =>
      rw [Nat.testBit_bit_succ, ih]
      simp only [Nat.succ_lt_succ_iff]
      congr 2
      lia

theorem codeOf_codeOf (b l : Nat) : codeOf (codeOf b l).toNat l = ((b % 2 ^ l : Nat) : Int) := by
  have key : ∀ i, (codeOf (codeOf b l).toNat l).toNat.testBit i = (b % 2 ^ l).testBit i := by
    intro i
    rw [testBit_codeOf, testBit_codeOf, Nat.testBit_mod_two_pow]
    by_cases hi : i < l
    · simp only [hi, decide_true, Bool.true_and, show l - 1 - i < l by lia]
      congr 1
      lia
    · simp [hi]
  have := Nat.eq_of_testBit_eq key
  rw [← codeOf_toNat, this]

theorem codeOf_eq_iff (t c l : Nat) (hc : c < 2 ^ l) :
    codeOf t l = c ↔ t % 2 ^ l = (codeOf c l).toNat := by
  constructor
  · intro h
    have := codeOf_codeOf t l
    rw [h, Int.toNat_natCast] at this
    lia
  · intro h
    rw [← codeOf_mod t l l le_rfl, h, codeOf_codeOf, Nat.mod_eq_of_lt hc]

theorem idec_snoc (C S : List Int) (b n hi : Nat) (h1 : 1 ≤ n) (h : n ≤ hi + 1) :
    idec C S b n (hi + 1) = if (idec C S b n hi).2 ≠ 0 then idec C S b n hi
      else if HitC C b (hi + 1) then (slotC C S b (hi + 1), ((hi + 1 : Nat) : Int)) else (-1, 0) := by
  by_cases hn : n = hi + 1
  · subst hn
    have e1 : idec C S b (hi + 1) hi = (-1, 0) := by rw [idec, if_pos (by lia)]
    have e2 : idec C S b (hi + 2) (hi + 1) = (-1, 0) := by rw [idec, if_pos (by lia)]
    rw [e1, idec, if_neg (by lia)]
    simp only [ne_eq, not_true_eq_false, if_false]
    by_cases hit : HitC C b (hi + 1)
    · rw [if_pos hit, if_pos hit]
    · rw [if_neg hit, if_neg hit, e2]
  · have e1 : idec C S b n (hi + 1) = if HitC C b n then (slotC C S b n, (n : Int)) else idec C S b (n + 1) (hi + 1) := by
      rw [idec, if_neg (by lia)]
    have e2 : idec C S b n hi = if HitC C b n then (slotC C S b n, (n : Int)) else idec C S b (n + 1) hi := by
      rw [idec, if_neg (by lia)]
    rw [e1, e2]
    by_cases hit : HitC C b n
    · rw [if_pos hit, if_pos hit, if_pos (by simp only [ne_eq]; lia)]
    · rw [if_neg hit, if_neg hit]
      exact idec_snoc C S b (n + 1) hi (by lia) (by lia)
termination_by hi + 1 - n
decreasing_by lia

end Inflate
