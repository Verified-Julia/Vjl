import Inflate.Tables

open Vjl

namespace Inflate

def lzc (xs : List Int) (b : Int) : Nat → List Int
  | 0 => xs
  | a + 1 => lzc (xs ++ [xs⟦(xs.length : Int) - b + 1⟧]) b a

theorem lzc_length (xs : List Int) (b : Int) (a : Nat) : (lzc xs b a).length = xs.length + a := by
  induction a generalizing xs with
  | zero => rfl
  | succ a ih => simp only [lzc, ih, List.length_append, List.length_singleton]; lia

theorem lzc_snoc (xs : List Int) (b : Int) (a : Nat) :
    lzc xs b (a + 1) = lzc xs b a ++ [(lzc xs b a)⟦((lzc xs b a).length : Int) - b + 1⟧] := by
  induction a generalizing xs with
  | zero => rfl
  | succ a ih => rw [lzc, ih, lzc]

theorem idx_append_left' (l m : List Int) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ l.length) : (l ++ m)⟦k⟧ = l⟦k⟧ :=
  idx_append_left l m k h1 h2

theorem lzc_idx (xs : List Int) (b : Int) (a : Nat) (k : Int) (h1 : 1 ≤ k) (h2 : k ≤ xs.length) :
    (lzc xs b a)⟦k⟧ = xs⟦k⟧ := by
  induction a generalizing xs with
  | zero => rfl
  | succ a ih =>
    rw [lzc, ih _ (by simp; lia), idx_append_left' _ _ _ h1 h2]

theorem lzc_take (xs : List Int) (b : Int) (a a' : Nat) (h : a' ≤ a) :
    (lzc xs b a).take (xs.length + a') = lzc xs b a' := by
  induction a with
  | zero => rw [show a' = 0 by lia, Nat.add_zero, lzc]; exact List.take_length
  | succ a ih =>
    by_cases ha : a' = a + 1
    · subst ha; rw [← lzc_length xs b (a + 1)]; exact List.take_length
    · rw [lzc_snoc, List.take_append_of_le_length (by rw [lzc_length]; lia), ih (by lia)]

theorem lzc_append_left (xs ys : List Int) (b : Int) (a : Nat) (h1 : 1 ≤ b) (h2 : b ≤ ys.length) :
    lzc (xs ++ ys) b a = xs ++ lzc ys b a := by
  induction a generalizing ys with
  | zero => rfl
  | succ a ih =>
    rw [lzc, lzc]
    have e : (xs ++ ys)⟦((xs ++ ys).length : Int) - b + 1⟧ = ys⟦(ys.length : Int) - b + 1⟧ := by
      rw [List.length_append, idx_append_right _ _ _ (by lia)]
      congr 1
      push_cast
      ring
    rw [e, List.append_assoc, ih _ (by simp; lia)]

theorem repeat_eq (out : List Int) (b a : Int) (h1 : 1 ≤ b) (h2 : b ≤ out.length) :
    Specs.inflate_repeat out b a = lzc out b a.toNat := by
  obtain ⟨m, hm⟩ : ∃ m : Nat, a.toNat = m := ⟨_, rfl⟩
  induction m generalizing out a with
  | zero =>
    rw [Specs.inflate_repeat, if_pos (by lia), hm]
    rfl
  | succ m ih =>
    rw [Specs.inflate_repeat, if_neg (by lia), ih _ (a - 1) (by simp; lia) (by lia), hm, lzc,
      show (a - 1).toNat = m by lia]
    congr 3
    exact hlen_eq _ _ (by lia) (by lia)

def store8 (buf : List Int) (i x : Int) : List Int :=
  buf⟦i ↦ x % 256⟧⟦i + 1 ↦ x / 256 % 256⟧⟦i + 2 ↦ x / 65536 % 256⟧⟦i + 3 ↦ x / 16777216 % 256⟧
    ⟦i + 4 ↦ x / 4294967296 % 256⟧⟦i + 5 ↦ x / 1099511627776 % 256⟧⟦i + 6 ↦ x / 281474976710656 % 256⟧
    ⟦i + 7 ↦ x / 72057594037927936 % 256⟧

theorem lzc_get (xs : List Int) (b : Int) (a : Nat) (hb1 : 1 ≤ b) (hb2 : b ≤ xs.length) (k : Int) (h1 : 1 ≤ k)
    (h2 : k ≤ xs.length + a) : (lzc xs b a)⟦k⟧ = if k ≤ xs.length then xs⟦k⟧ else (lzc xs b a)⟦k - b⟧ := by
  induction a with
  | zero => rw [if_pos (by lia)]; rfl
  | succ a ih =>
    have hl := lzc_length xs b a
    rw [lzc_snoc]
    by_cases hk : k ≤ xs.length + a
    · rw [idx_append_left _ _ _ h1 (by rw [hl]; lia), ih hk]
      split
      · rfl
      · rw [idx_append_left _ _ _ (by lia) (by rw [hl]; lia)]
    · have hk' : k = ((lzc xs b a).length : Int) + 1 := by rw [hl]; push_cast; lia
      rw [idx_append_right _ _ _ (by rw [hl]; lia), if_neg (by lia),
        idx_append_left _ _ _ (by lia) (by rw [hl]; lia),
        show k - ((lzc xs b a).length : Int) = 1 by lia,
        show k - b = ((lzc xs b a).length : Int) - b + 1 by lia]
      rfl

theorem take_idx' (xs : List Int) (n : Int) (k : Int) (h0 : 0 ≤ n) (h1 : 1 ≤ k) (h2 : k ≤ n) :
    (xs.take n.toNat)⟦k⟧ = xs⟦k⟧ := idx_take xs n.toNat k h1 (by lia)

theorem store8_len (buf : List Int) (i x : Int) : (store8 buf i x).length = buf.length := by
  simp [store8, iset]

theorem store8_idx (buf : List Int) (i x k : Int) (hi : 1 ≤ i) (hn : i + 7 ≤ buf.length) (hk : 1 ≤ k) :
    (store8 buf i x)⟦k⟧ = if i ≤ k ∧ k ≤ i + 7 then x / 2 ^ (8 * (k - i)).toNat % 256 else buf⟦k⟧ := by
  unfold store8
  iterate 8 (rw [idx_iset (by lia) (by first | lia | (simp only [length_iset]; lia)) hk])
  by_cases h : i ≤ k ∧ k ≤ i + 7
  · rw [if_pos h]
    obtain ⟨j, hj⟩ : ∃ j : Nat, k = i + j := ⟨(k - i).toNat, by lia⟩
    have : j < 8 := by lia
    subst hj
    interval_cases j <;> simp
  · rw [if_neg h]
    repeat rw [if_neg (by lia)]

theorem load_byte (buf : List Int) (hb : ∀ x ∈ buf, IntTy.u8.InRange x) (src : Int) (j : Nat) (hj : j < 8)
    (h1 : 1 ≤ src) (h2 : src + 7 ≤ buf.length) :
    ((streamBits buf (8 * (src - 1)) 64 : Nat) : Int) / 2 ^ (8 * j) % 256 = buf⟦src + j⟧ := by
  rw [idx_eq_streamBits hb (by lia) (by lia)]
  have e : (((streamBits buf (8 * (src - 1)) 64 : Nat) : Int) / 2 ^ (8 * j) % 256) =
      ((streamBits buf (8 * (src - 1)) 64 / 2 ^ (8 * j) % 2 ^ 8 : Nat) : Int) := by push_cast; rfl
  rw [e, streamBits_div _ _ _ _ (by lia), streamBits_mod _ _ _ _ (by lia)]
  congr 2
  push_cast
  ring

theorem lzc_idx_prefix (xs : List Int) (b : Int) (a a' : Nat) (h : a' ≤ a) (k : Int) (h1 : 1 ≤ k)
    (h2 : k ≤ xs.length + a') : (lzc xs b a)⟦k⟧ = (lzc xs b a')⟦k⟧ := by
  rw [← lzc_take xs b a a' h, idx_take _ _ _ h1 (by lia)]

theorem u8_lshr (x : Int) (h0 : 0 ≤ x) (h : x < 2 ^ 64) (k : Int) (hk0 : 0 ≤ k) (hk : k < 64) :
    IntTy.u8.wrap (IntTy.u64.wrap (BitOp.apply .u64 .lshr x k)) = x / 2 ^ k.toNat % 256 := by
  rw [lshr_u64 _ _ h0 h hk0 hk]
  simp only [IntTy.wrap, IntTy.min, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false, sub_zero, add_zero]
  rw [show x = ((x.toNat : Nat) : Int) by lia]
  push_cast
  rw [Int.toNat_natCast]

theorem u8_mod (x : Int) : IntTy.u8.wrap x = x % 256 := by
  simp only [IntTy.wrap, IntTy.min, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false, sub_zero, add_zero]
  norm_num

theorem copy_chunk (buf X : List Int) (o op dist : Int) (a : Nat) (hb : ∀ x ∈ buf, IntTy.u8.InRange x)
    (hX : (X.length : Int) = op - 1) (ha : (a : Int) = o - op) (hop : 1 ≤ op) (hd : 8 ≤ dist) (hdo : dist ≤ op - 1)
    (hfit : o + 7 ≤ buf.length) (hpre : buf.take (o - 1).toNat = lzc X dist a) :
    (store8 buf o (streamBits buf (8 * (o - dist - 1)) 64)).take (o + 8 - 1).toNat = lzc X dist (a + 8) := by
  have hl := lzc_length X dist (a + 8)
  have hla := lzc_length X dist a
  apply list_ext_idx
  · rw [List.length_take, store8_len, Nat.min_eq_left (by lia), hl]; lia
  · intro k h1 h2
    rw [List.length_take, store8_len, Nat.min_eq_left (by lia)] at h2
    rw [take_idx' _ _ _ (by lia) h1 (by lia), store8_idx _ _ _ _ (by lia) hfit h1,
      lzc_get _ _ _ (by lia) (by lia) _ h1 (by lia)]
    by_cases hk : o ≤ k ∧ k ≤ o + 7
    · rw [if_pos hk, if_neg (by lia)]
      obtain ⟨j, hj⟩ : ∃ j : Nat, k - o = j := ⟨(k - o).toNat, by lia⟩
      rw [show (8 * (k - o)).toNat = 8 * j by lia, load_byte buf hb (o - dist) j (by lia) (by lia) (by lia),
        show o - dist + (j : Int) = k - dist by lia]
      have e1 : buf⟦k - dist⟧ = (buf.take (o - 1).toNat)⟦k - dist⟧ := (take_idx' _ _ _ (by lia) (by lia) (by lia)).symm
      rw [e1, hpre, lzc_idx_prefix X dist (a + 8) a (by lia) _ (by lia) (by lia)]
    · rw [if_neg hk]
      have e1 : buf⟦k⟧ = (buf.take (o - 1).toNat)⟦k⟧ := (take_idx' _ _ _ (by lia) h1 (by lia)).symm
      rw [e1, hpre, lzc_get _ _ _ (by lia) (by lia) _ h1 (by lia)]
      split
      · rfl
      · rw [lzc_idx_prefix X dist (a + 8) a (by lia) _ (by lia) (by lia)]

theorem copy_byte (buf X : List Int) (op dist k : Int) (hX : (X.length : Int) = op - 1) (hop : 1 ≤ op) (hd : 1 ≤ dist)
    (hdo : dist ≤ op - 1) (hk : 0 ≤ k) (hfit : op + k ≤ buf.length)
    (hpre : buf.take (op - 1 + k).toNat = lzc X dist k.toNat) :
    (buf⟦op + k ↦ buf⟦op + k - dist⟧⟧).take (op - 1 + (k + 1)).toNat = lzc X dist (k + 1).toNat := by
  have hl := lzc_length X dist (k + 1).toNat
  apply list_ext_idx
  · rw [List.length_take, length_iset, Nat.min_eq_left (by lia), hl]; lia
  · intro j h1 h2
    rw [List.length_take, length_iset, Nat.min_eq_left (by lia)] at h2
    rw [take_idx' _ _ _ (by lia) h1 (by lia), idx_iset (by lia) (by lia) h1, show (k + 1).toNat = k.toNat + 1 by lia,
      lzc_snoc]
    have hla := lzc_length X dist k.toNat
    by_cases hj : j = op + k
    · rw [if_pos hj, idx_append_right _ _ _ (by rw [hla]; lia),
        show j - ((lzc X dist k.toNat).length : Int) = 1 by rw [hla]; lia]
      have e1 : buf⟦op + k - dist⟧ = (buf.take (op - 1 + k).toNat)⟦op + k - dist⟧ :=
        (take_idx' _ _ _ (by lia) (by lia) (by lia)).symm
      rw [e1, hpre, show op + k - dist = ((lzc X dist k.toNat).length : Int) - dist + 1 by rw [hla]; lia]
      rfl
    · rw [if_neg hj, idx_append_left _ _ _ h1 (by rw [hla]; lia)]
      have e1 : buf⟦j⟧ = (buf.take (op - 1 + k).toNat)⟦j⟧ := (take_idx' _ _ _ (by lia) h1 (by lia)).symm
      rw [e1, hpre]

structure CopyBytes (buf old_buf : List Int) (op dist len k : Int) : Prop where
  len_eq : buf.length = old_buf.length
  low : 0 ≤ k
  high : k ≤ len
  prefix_eq : buf.take (op - 1 + k).toNat = lzc (old_buf.take (op - 1).toNat) dist k.toNat

structure CopyWords (buf old_buf : List Int) (op dist len src stop o : Int) : Prop where
  len_eq : buf.length = old_buf.length
  far : 8 ≤ dist
  fits : stop + 7 ≤ buf.length
  src_eq : src = o - dist
  low : op ≤ o
  high : o ≤ stop + 7
  aligned : (o - op) % 8 = 0
  prefix_eq : buf.take (o - 1).toNat = lzc (old_buf.take (op - 1).toNat) dist (o - op).toNat

theorem lzc_one (X : List Int) (a : Nat) (hX : 1 ≤ X.length) (k : Int) (h1 : (X.length : Int) < k)
    (h2 : k ≤ X.length + a) : (lzc X 1 a)⟦k⟧ = X⟦(X.length : Int)⟧ := by
  obtain ⟨n, hn⟩ : ∃ n : Nat, k = X.length + n := ⟨(k - X.length).toNat, by lia⟩
  subst hn
  induction n with
  | zero => lia
  | succ n ih =>
    rw [lzc_get _ _ _ (by lia) (by lia) _ (by lia) h2, if_neg (by lia)]
    by_cases hn : n = 0
    · subst hn
      rw [show (X.length : Int) + ((0 + 1 : Nat) : Int) - 1 = X.length by push_cast; ring,
        lzc_idx _ _ _ _ (by lia) le_rfl]
    · rw [show (X.length : Int) + ((n + 1 : Nat) : Int) - 1 = X.length + (n : Int) by push_cast; ring]
      exact ih (by lia) (by lia)

theorem run_byte_nat : ∀ b : Nat, b < 256 → ∀ j : Nat, j < 8 → b * 72340172838076673 / 2 ^ (8 * j) % 256 = b := by
  decide +kernel

theorem run_byte (b : Int) (h0 : 0 ≤ b) (h : b < 256) (j : Nat) (hj : j < 8) :
    b * 72340172838076673 / 2 ^ (8 * j) % 256 = b := by
  obtain ⟨n, rfl⟩ : ∃ n : Nat, b = n := ⟨b.toNat, by lia⟩
  have := run_byte_nat n (by lia) j hj
  exact_mod_cast this

theorem copy_run (buf X : List Int) (o op : Int) (a : Nat) (hX : (X.length : Int) = op - 1)
    (ha : (a : Int) = o - op) (hop : 2 ≤ op) (hfit : o + 7 ≤ buf.length)
    (hb0 : 0 ≤ X⟦op - 1⟧) (hb1 : X⟦op - 1⟧ < 256)
    (hpre : buf.take (o - 1).toNat = lzc X 1 a) :
    (store8 buf o (X⟦op - 1⟧ * 72340172838076673)).take (o + 8 - 1).toNat = lzc X 1 (a + 8) := by
  rw [← hX] at hb0 hb1 ⊢
  have hl := lzc_length X 1 (a + 8)
  have hla := lzc_length X 1 a
  apply list_ext_idx
  · rw [List.length_take, store8_len, Nat.min_eq_left (by lia), hl]; lia
  · intro k h1 h2
    rw [List.length_take, store8_len, Nat.min_eq_left (by lia)] at h2
    rw [take_idx' _ _ _ (by lia) h1 (by lia), store8_idx _ _ _ _ (by lia) hfit h1]
    by_cases hk : o ≤ k ∧ k ≤ o + 7
    · rw [if_pos hk, lzc_one X (a + 8) (by lia) k (by lia) (by lia)]
      obtain ⟨j, hj⟩ : ∃ j : Nat, k - o = j := ⟨(k - o).toNat, by lia⟩
      rw [show (8 * (k - o)).toNat = 8 * j by lia]
      exact run_byte _ hb0 hb1 j (by lia)
    · rw [if_neg hk]
      have e1 : buf⟦k⟧ = (buf.take (o - 1).toNat)⟦k⟧ := (take_idx' _ _ _ (by lia) h1 (by lia)).symm
      rw [e1, hpre, lzc_idx_prefix X 1 (a + 8) a (by lia) _ (by lia) (by lia)]

theorem u8_idx (xs : List Int) (H : ∀ x ∈ xs, IntTy.u8.InRange x) (i : Int) (h1 : 1 ≤ i) (h2 : i ≤ xs.length) :
    0 ≤ xs⟦i⟧ ∧ xs⟦i⟧ < 256 := by
  have h := inRange_idx H h1 h2
  simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false] at h
  constructor <;> lia

structure CopyRun (buf old_buf : List Int) (op dist len v stop o : Int) : Prop where
  len_eq : buf.length = old_buf.length
  one : dist = 1
  far : 2 ≤ op
  fits : stop + 7 ≤ buf.length
  val : v = (old_buf.take (op - 1).toNat)⟦op - 1⟧ * 72340172838076673
  byte0 : 0 ≤ (old_buf.take (op - 1).toNat)⟦op - 1⟧
  byte1 : (old_buf.take (op - 1).toNat)⟦op - 1⟧ < 256
  low : op ≤ o
  high : o ≤ stop + 7
  aligned : (o - op) % 8 = 0
  prefix_eq : buf.take (o - 1).toNat = lzc (old_buf.take (op - 1).toNat) 1 (o - op).toNat

end Inflate
