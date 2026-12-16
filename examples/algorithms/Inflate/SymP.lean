import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem sym_idx (bb : Int) (h0 : 0 ≤ bb) (h : bb < 2 ^ 64) (k : Nat) (hk : k ≤ 64) (m : Int) (hm : m = 2 ^ k - 1) :
    IntTy.u64.wrap (BitOp.apply .u64 .and bb m) = ((bb.toNat % 2 ^ k : Nat) : Int) := by
  rw [hm, and_low_u64 _ h0 h k hk, show bb = ((bb.toNat : Nat) : Int) by vjl_lia]
  push_cast
  rw [Int.toNat_natCast]

theorem sym_found (C S : List Int) (kind : Int) (bb : Nat) (tb : Nat) (htb : tb ≤ 15)
    (hnz : tabE kind (idec C S (bb % 2 ^ tb) 1 tb) ≠ 0) :
    tabE kind (idec C S (bb % 2 ^ tb) 1 tb) = tabE kind (idec C S bb 1 15) := by
  have hf : (idec C S (bb % 2 ^ tb) 1 tb).2 ≠ 0 := by
    intro hz; unfold tabE at hnz; rw [if_pos hz] at hnz; exact hnz rfl
  rw [idec_mod C S bb 1 tb tb le_rfl] at hf ⊢
  rw [idec_extend C S bb 1 tb 15 htb hf]

theorem inflate_litsym__inbounds.proof : inflate_litsym__inbounds.Obligations := by
  vjl_auto2
  all_goals
    have hB := u64_bounds bb_range
    have hi := sym_idx bb hB.1 hB.2 11 (by vjl_lia) 2047 (by norm_num)
    have hlt : bb.toNat % 2 ^ 11 < 2 ^ 11 := Nat.mod_lt _ (by positivity)
  all_goals first
    | exact i64_in (by vjl_lia) (by vjl_lia)
    | (rw [hi]; constructor <;> push_cast <;> vjl_lia)
    | skip
  all_goals
    have ht := tab_eq (bb.toNat % 2 ^ 11) hlt
    rw [← hi] at ht
  case «inflate_litsym__inbounds.entry.post(littab,bb).2» =>
    have hnz : ¬littab⟦IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.and bb 2047) + 1⟧ = 0 := by with_reducible assumption
    rw [ht] at hnz ⊢
    exact sym_found litcount litsorted 0 bb.toNat 11 (by vjl_lia) hnz
  case «inflate_litsym__inbounds.entry.post(res)» _ hne =>
    have heq := inflate_slow__inbounds_post
    have hlit := inflate_lit_entry__inbounds_post
    rw [hlit, ← heq]
    have hv := idec_val litcount litsorted sorted_sym bb.toNat 1 15
    rw [← heq] at hv
    unfold tabE entryOf
    rw [if_neg hne, if_pos rfl]
  case «inflate_litsym__inbounds.entry.post(littab,bb)» =>
    have h0 : littab⟦IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.and bb 2047) + 1⟧ = 0 := by with_reducible assumption
    rw [h0, ← inflate_slow__inbounds_post]
    unfold tabE
    rw [if_pos (by simp only; vjl_lia)]
  all_goals
    have hv := idec_val litcount litsorted sorted_sym bb.toNat 1 15
    rw [← inflate_slow__inbounds_post] at hv
    rcases hv with hv | hv
    · simp only [Prod.mk.injEq] at hv; vjl_lia
    · simp only at hv; vjl_lia

theorem inflate_distsym__inbounds.proof : inflate_distsym__inbounds.Obligations := by
  vjl_auto2
  all_goals
    have hB := u64_bounds bb_range
    have hi := sym_idx bb hB.1 hB.2 8 (by vjl_lia) 255 (by norm_num)
    have hlt : bb.toNat % 2 ^ 8 < 2 ^ 8 := Nat.mod_lt _ (by positivity)
  all_goals first
    | exact i64_in (by vjl_lia) (by vjl_lia)
    | (rw [hi]; constructor <;> push_cast <;> vjl_lia)
    | skip
  all_goals
    have ht := tab_eq (bb.toNat % 2 ^ 8) hlt
    rw [← hi] at ht
  case «inflate_distsym__inbounds.entry.post(distab,bb).2» =>
    have hnz : ¬distab⟦IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.and bb 255) + 1⟧ = 0 := by with_reducible assumption
    rw [ht] at hnz ⊢
    exact sym_found distcount distsorted 1 bb.toNat 8 (by vjl_lia) hnz
  case «inflate_distsym__inbounds.entry.post(res)» _ hne =>
    have heq := inflate_slow__inbounds_post
    have hlit := inflate_dist_entry__inbounds_post
    rw [hlit, ← heq]
    have hv := idec_val distcount distsorted sorted_sym bb.toNat 1 15
    rw [← heq] at hv
    unfold tabE entryOf
    rw [if_neg hne, if_neg (by decide), if_pos rfl]
  case «inflate_distsym__inbounds.entry.post(distab,bb)» =>
    have h0 : distab⟦IntTy.u64.wrap (BitOp.apply IntTy.u64 BitOp.and bb 255) + 1⟧ = 0 := by with_reducible assumption
    rw [h0, ← inflate_slow__inbounds_post]
    unfold tabE
    rw [if_pos (by simp only; vjl_lia)]
  all_goals
    have hv := idec_val distcount distsorted sorted_sym bb.toNat 1 15
    rw [← inflate_slow__inbounds_post] at hv
    rcases hv with hv | hv
    · simp only [Prod.mk.injEq] at hv; vjl_lia
    · simp only at hv; vjl_lia

end Inflate
