import Inflate.Steps

open Vjl

namespace Inflate

theorem ordK_range (j : Int) (h0 : 0 ≤ j) (h : j ≤ 18) : 0 ≤ ordK j ∧ ordK j ≤ 18 := by
  interval_cases j <;> decide

theorem ordK_inj (a b : Int) (ha0 : 0 ≤ a) (ha : a ≤ 18) (hb0 : 0 ≤ b) (hb : b ≤ 18) (h : ordK a = ordK b) : a = b := by
  interval_cases a <;> interval_cases b <;> first | rfl | (exfalso; revert h; decide)

theorem clsum_zero (d : List Int) (q0 : Int) (j : Nat) (k : Int) (h : ∀ j' : Nat, j' < j → ordK j' ≠ k) :
    clsum d q0 j k = 0 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [clsum]
    rw [ih (fun j' hj => h j' (by lia)), if_neg (h j (by lia))]
    rfl

theorem cl_step (cllens : List Int) (d : List Int) (q0 j k0 v : Int) (hj0 : 0 ≤ j) (hj : j ≤ 18)
    (hk0 : k0 = ordK j) (hv : v = bits d (q0 + 3 * j) 3) (hlen : (cllens.length : Int) = 19)
    (vals : ∀ k, 0 ≤ k → k ≤ 18 → cllens⟦k + 1⟧ = clsum d q0 j.toNat k) :
    ∀ k, 0 ≤ k → k ≤ 18 → cllens⟦k0 + 1 ↦ v⟧⟦k + 1⟧ = clsum d q0 (j + 1).toNat k := by
  intro k h1 h2
  have hr := ordK_range j hj0 hj
  rw [idx_iset (by lia) (by lia) (by lia), show (j + 1).toNat = j.toNat + 1 by lia]
  simp only [clsum]
  rw [show ((j.toNat : Nat) : Int) = j by lia]
  by_cases hk : k + 1 = k0 + 1
  · rw [if_pos hk, if_pos (by lia), clsum_zero d q0 j.toNat k (fun j' hj' heq => by
      have := ordK_inj j' j (by lia) (by lia) hj0 hj (by lia)
      lia), hv]
    ring
  · rw [if_neg hk, if_neg (by lia), vals k h1 h2]
    ring

theorem ordK_even (j : Int) (h4 : 4 ≤ j) (h : j ≤ 18) (he : j.tmod 2 = 0) : ordK j = 8 + (j - 4) / 2 := by
  have ht : j.tmod 2 = _ := Int.tmod_eq_emod
  rw [if_pos (Or.inl (by lia))] at ht
  have : j % 2 = 0 := by simp at ht; lia
  unfold ordK
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_pos this]

theorem ordK_odd (j : Int) (h4 : 4 ≤ j) (h : j ≤ 18) (he : ¬j.tmod 2 = 0) : ordK j = 7 - (j - 4) / 2 := by
  have ht : j.tmod 2 = _ := Int.tmod_eq_emod
  rw [if_pos (Or.inl (by lia))] at ht
  have : ¬j % 2 = 0 := by simp at ht; lia
  unfold ordK
  rw [if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg (by lia), if_neg this]

theorem clens_inv {buf cllens : List Int} {nin bb ip cnt ip0 cnt0 j ncode b1 i1 c1 : Int}
    (hinv : ClLoop buf nin cllens bb ip cnt ip0 cnt0 j ncode) (hj : j < ncode) (hn : ncode ≤ 19)
    (hw1 : Window (buf.take nin.toNat) b1 i1 c1) (hpos : 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt)
    (hc : 56 ≤ c1) (hi7 : i1 ≤ ip + 7) :
    ClLoop buf nin (cllens⟦ordK j + 1 ↦ ((b1.toNat % 8 : Nat) : Int)⟧) ((b1.toNat / 2 ^ (3 : Int).toNat : Nat) : Int)
      i1 (c1 - 3) ip0 cnt0 (j + 1) ncode := by
  obtain ⟨hlen, hlow, hhigh, hwin, hp, hipb, hvals, hsmall⟩ := hinv
  obtain ⟨W, hW1, hW2, hW3⟩ := window_nat hw1
  have hr := ordK_range j hlow (by lia)
  have hbits : ((b1.toNat % 8 : Nat) : Int) = bits (buf.take nin.toNat) (8 * (ip0 - 1) - cnt0 + 3 * j) 3 := by
    rw [hW3, show (8 : Nat) = 2 ^ 3 by rfl, streamBits_mod _ _ _ _ (by lia), bits_eq,
      show 8 * (i1 - 1) - c1 = 8 * (ip0 - 1) - cnt0 + 3 * j by lia]
    rfl
  refine ⟨by rw [length_iset]; exact hlen, by lia, by lia, window_shift hw1 (by norm_num) (by norm_num; lia), by norm_num; lia,
    by lia, cl_step cllens _ _ j _ _ hlow (by lia) rfl hbits hlen hvals, ?_⟩
  intro k h1 h2
  rw [idx_iset (by lia) (by lia) h1]
  split
  · have : b1.toNat % 8 < 8 := Nat.mod_lt _ (by lia)
    constructor <;> lia
  · exact hsmall k h1 h2

theorem clens_inv2 {buf cllens : List Int} {nin bb ip cnt ip0 cnt0 j ncode b1 i1 c1 idx v b' : Int}
    (hinv : ClLoop buf nin cllens bb ip cnt ip0 cnt0 j ncode) (hj : j < ncode) (hn : ncode ≤ 19)
    (hw1 : Window (buf.take nin.toNat) b1 i1 c1) (hpos : 8 * (i1 - 1) - c1 = 8 * (ip - 1) - cnt)
    (hc : 56 ≤ c1) (hi7 : i1 ≤ ip + 7) (hidx : idx = ordK j + 1) (hv : v = ((b1.toNat % 8 : Nat) : Int))
    (hb : b' = ((b1.toNat / 2 ^ (3 : Int).toNat : Nat) : Int)) :
    ClLoop buf nin (cllens⟦idx ↦ v⟧) b' i1 (c1 - 3) ip0 cnt0 (j + 1) ncode := by
  subst hidx hv hb
  exact clens_inv hinv hj hn hw1 hpos hc hi7

theorem cl_and7 (b : Int) (h0 : 0 ≤ b) (h : b < 2 ^ 64) :
    IntTy.u64.wrap (BitOp.apply .u64 .and b 7) = ((b.toNat % 8 : Nat) : Int) := by
  rw [show (7 : Int) = 2 ^ 3 - 1 by norm_num, and_low_u64 _ h0 h 3 (by lia), show b = ((b.toNat : Nat) : Int) by lia]
  push_cast
  rw [Int.toNat_natCast]

end Inflate
