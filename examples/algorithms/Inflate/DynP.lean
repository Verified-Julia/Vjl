import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

set_option maxHeartbeats 800000 in
theorem inflate_dynamic!.proof : inflate_dynamic!.Obligations := by
  vjl_auto2 keep
  all_goals
    try dsimp only at *
    have hd := length_take_toNat buf nin pre₁ pre₂
  all_goals try (
    have hc64 := inflate_refill_post₁.high
    have f1 : IntTy.u64.wrap (BitOp.apply .u64 .and b1 31) = snlen (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) - 257 := by
      rw [win_field0 inflate_refill_post₁ 5 (by vjl_lia) 31 (by norm_num)]
      simp only [snlen, Specs.inflate_nlen]
      rw [show (8 * (ip0 - 1) - cnt0 - 3) + 3 = 8 * (i1 - 1) - c1 by vjl_lia]; push_cast; ring
    have f2 : IntTy.u64.wrap (BitOp.apply .u64 .and (IntTy.u64.wrap (BitOp.apply .u64 .lshr b1 5)) 31) =
        sndist (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) - 1 := by
      rw [win_field inflate_refill_post₁ 5 5 (by vjl_lia) (by vjl_lia) 31 (by norm_num)]
      simp only [sndist, Specs.inflate_ndist]
      rw [show (8 * (ip0 - 1) - cnt0 - 3) + 8 = 8 * (i1 - 1) - c1 + 5 by vjl_lia]; push_cast; ring
    have f3 : IntTy.u64.wrap (BitOp.apply .u64 .and (IntTy.u64.wrap (BitOp.apply .u64 .lshr b1 10)) 15) =
        sncode (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) - 4 := by
      rw [win_field inflate_refill_post₁ 10 4 (by vjl_lia) (by vjl_lia) 15 (by norm_num)]
      simp only [sncode, Specs.inflate_ncode]
      rw [show (8 * (ip0 - 1) - cnt0 - 3) + 13 = 8 * (i1 - 1) - c1 + 10 by vjl_lia]; push_cast; ring
    have bn : 257 ≤ snlen (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) ∧ snlen (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) < 289 := by
      have := bits_lt (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 3) 5; simp only [snlen, Specs.inflate_nlen]; push_cast at this; vjl_lia
    have bd : 1 ≤ sndist (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) ∧ sndist (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) < 33 := by
      have := bits_lt (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 8) 5; simp only [sndist, Specs.inflate_ndist]; push_cast at this; vjl_lia
    have bc : 4 ≤ sncode (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) ∧ sncode (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) < 20 := by
      have := bits_lt (List.take nin.toNat buf) ((8 * (ip0 - 1) - cnt0 - 3) + 13) 4; simp only [sncode, Specs.inflate_ncode]; push_cast at this; vjl_lia
    simp only [f1, f2, f3, sub_add_cancel] at *
    have hw1s := win_shift inflate_refill_post₁ 14 (by vjl_lia) (by vjl_lia))
  case «inflate_dynamic!.entry.post(_,i1,_,0,0,-1)» =>
    refine ⟨?_, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    all_goals try assumption
    intro ⟨⟨_, h1, _⟩, _, _⟩
    have : 286 < snlen (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) := by with_reducible assumption
    lia
  case «inflate_dynamic!.entry.post(_,i1,_,0,0,-1).2» =>
    refine ⟨?_, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    all_goals try assumption
    intro ⟨⟨_, _, h1⟩, _, _⟩
    have : 30 < sndist (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) := by with_reducible assumption
    lia
  case «inflate_dynamic!.entry.pre.inflate_clens!» =>
    exact ⟨⟨trivial, trivial⟩, pre₁, pre₂, pre₃, by vjl_lia, hw1s, by rw [List.length_replicate]; rfl, by vjl_lia, by vjl_lia⟩
  all_goals try (
    have hcleq : cllens' = sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) := by
      apply list_ext_idx (by rw [sclens_len]; vjl_lia)
      intro k h1 h2
      have e1 := inflate_clens!_post₅ (k - 1) (by vjl_lia) (by vjl_lia)
      have e2 := sclens_idx (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) (k - 1) (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)
      rw [show k - 1 + 1 = k by ring] at e1 e2
      rw [e1, e2, show 8 * (i1 - 1) - (c1 - 14) = (8 * (ip0 - 1) - cnt0 - 3) + 17 by vjl_lia]
    have htk : List.take (Int.toNat 19) cllens' = sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) := by
      rw [List.take_of_length_le (by vjl_lia), hcleq]
    simp only [htk] at *
    have hsv : ∀ k : Nat, 1 ≤ k → k ≤ (sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)).length →
        (sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3))⟦(k : Int)⟧ ≤ 7 := by
      intro k h1 h2; rw [sclens_len] at h2; rw [← hcleq]; exact (inflate_clens!_post₆ k (by vjl_lia) (by vjl_lia)).2)
  case «inflate_dynamic!.entry.pre.inflate_sort!» =>
    refine ⟨by simp only [Obl, true_and, and_true]; try first | exact True.intro | (with_reducible assumption) | exact Ne.symm (by with_reducible assumption), by rw [List.length_replicate]; rfl, inflate_counts!_post₁, by vjl_lia, by vjl_lia, by rw [List.length_replicate]; rfl, by vjl_lia,
      fun k h1 h2 => ⟨(inflate_clens!_post₆ k h1 h2).1, by have := (inflate_clens!_post₆ k h1 h2).2; vjl_lia⟩, inflate_counts!_post₂,
      fun x hx => by rw [List.eq_of_mem_replicate hx]; norm_num⟩
  case «inflate_dynamic!.entry.post(b2,i2,c2,0,0,-1)» =>
    refine ⟨?_, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    all_goals try assumption
    intro ⟨_, ⟨_, h1⟩, _⟩
    have e2 : ¬res = (32768 : Int) := by with_reducible assumption
    exact e2 (inflate_counts!_post₃.trans h1)
  all_goals try (
    have hsl : (sorted'.length : Int) = 19 := by
      rw [inflate_sort!_post₁, List.length_replicate]; rfl
    have hcan : Canon (sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)) count' sorted' := ⟨fun l h1 h2 => inflate_counts!_post₂ l (by vjl_lia) (by vjl_lia), inflate_sort!_post₄⟩
    have hct : (junk.length : Int) = 128 := by
      have h : junk.length = Int.toNat 128 := by with_reducible assumption
      rw [h]; rfl)
  case «inflate_dynamic!.entry.pre.inflate_table!» =>
    refine ⟨⟨trivial, trivial, trivial⟩, by rw [hct]; rfl, by vjl_lia, by vjl_lia, inflate_counts!_post₁,
      fun l h1 h2 => by rw [inflate_counts!_post₂ l h1 h2]; have := hcount_le (sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)) l; rw [sclens_len] at this; constructor <;> vjl_lia,
      by have := startC_le_len (sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)) count' inflate_counts!_post₂; rw [sclens_len] at this; rw [hsl]; vjl_lia,
      by rw [hsl]; vjl_lia, inflate_sort!_post₃, by vjl_lia, by vjl_lia⟩
  all_goals try (
    have hsym : SymTabs tab' sorted' count' 2 7 := by
      have hte' : ∀ t : Nat, t < 2 ^ 7 → tab'⟦(t : Int) + 1⟧ = tabE 2 (idec count' sorted' t 1 7) := by
        intro t ht
        have h7 : ((t : Nat) : Int) < 2 ^ Int.toNat 7 := by
          have : ((t : Nat) : Int) < ((2 ^ 7 : Nat) : Int) := by exact_mod_cast ht
          exact this
        exact inflate_table!_post₂ t h7
      refine ⟨by rw [inflate_table!_post₁, hct]; rfl, hte', inflate_counts!_post₁,
        fun l h1 h2 => by rw [inflate_counts!_post₂ l h1 h2]; have := hcount_le (sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)) l; rw [sclens_len] at this; constructor <;> vjl_lia,
        by have := startC_le_len (sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)) count' inflate_counts!_post₂; rw [sclens_len] at this; rw [hsl]; vjl_lia,
        by rw [hsl]; vjl_lia, inflate_sort!_post₃⟩
    have hz : ∀ l, 8 ≤ l → l ≤ 15 → count'⟦l + 1⟧ = 0 := fun l h1 h2 => by
      rw [inflate_counts!_post₂ l (by vjl_lia) h2]; exact hcount_big _ hsv l h1)
  case «inflate_dynamic!.entry.pre.inflate_lens!» =>
    refine ⟨?_, pre₁, pre₂, pre₃, by vjl_lia, by have := inflate_clens!_post₂.high; vjl_lia, inflate_clens!_post₂, by vjl_lia, by vjl_lia, by vjl_lia, hsym, hz⟩
    simp only [Obl, true_and, and_true]
  all_goals try (
    have hpos2 : 8 * (i2 - 1) - c2 = (8 * (ip0 - 1) - cnt0 - 3) + 17 + 3 * sncode (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) := by vjl_lia
    have hend : sdynend (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) = cle (List.take nin.toNat buf) (8 * (i2 - 1) - c2) (sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)) 0 (-1) (snlen (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) + sndist (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)) := by
      rw [hpos2]; rfl
    have hdl : ∀ k, sdynlen (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) k = clv (List.take nin.toNat buf) (8 * (i2 - 1) - c2) (sclens (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)) 0 (-1) (snlen (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) + sndist (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)) k := by
      intro k; rw [hpos2]; rfl)
  case «inflate_dynamic!.entry.post(b3,i3,c3,0,0,-1)» =>
    refine ⟨?_, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    all_goals try (first | assumption | (rw [inflate_lens!_post₁]; assumption))
    intro ⟨_, _, h1, _⟩
    have := inflate_lens!_post₄ (by vjl_lia) _ hcan
    change sdynend _ _ ≥ 0 at h1
    rw [hend, this] at h1; lia
  case «inflate_dynamic!.entry.post(b3,i3,c3,0,0,-1).2» =>
    refine ⟨?_, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    all_goals try (first | assumption | (rw [inflate_lens!_post₁]; assumption))
    intro ⟨_, _, h1, _⟩
    have hfar : 8 * nin < 8 * (i3 - 1) - c3 := by with_reducible assumption
    obtain ⟨_, _, _, _, hcl⟩ := inflate_lens!_post₃ (by vjl_lia)
    change sdynend _ _ ≥ 0 at h1
    rw [hend, (hcl _ hcan).2 hfar] at h1; lia
  case «inflate_dynamic!.entry.post(b3,i3,c3,0,0,-1).3» =>
    refine ⟨?_, by simp, fun h => absurd h (by decide), fun _ => ?_⟩
    all_goals try (first | assumption | (rw [inflate_lens!_post₁]; assumption))
    intro ⟨_, _, _, h2⟩
    have h0 : lens'⟦257⟧ = 0 := by with_reducible assumption
    obtain ⟨_, _, _, _, hcl⟩ := inflate_lens!_post₃ (by vjl_lia)
    have := ((hcl _ hcan).1 (by vjl_lia)).2 256 (by vjl_lia) (by vjl_lia)
    rw [show (256 : Int) + 1 = 257 by rfl, h0, ← hdl] at this
    exact h2 this.symm
  case «inflate_dynamic!.entry.post(b3,i3,c3,_,_,0)» =>
    have h0 : ¬lens'⟦257⟧ = 0 := by with_reducible assumption
    obtain ⟨hw3, hi3, hmono, hsm, hcl⟩ := inflate_lens!_post₃ (by vjl_lia)
    obtain ⟨he, hv⟩ := (hcl _ hcan).1 (by vjl_lia)
    have hroom2 : res = (32768 : Int) := by with_reducible assumption
    refine ⟨?_, by simp, fun _ => ?_, fun h => absurd rfl h⟩
    all_goals try (first | assumption | (rw [inflate_lens!_post₁]; assumption))
    have h257 := hv 256 (by vjl_lia) (by vjl_lia)
    rw [show (256 : Int) + 1 = 257 by rfl, ← hdl] at h257
    have hsz : sizesok (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) := ⟨⟨by vjl_lia, by rw [hd]; vjl_lia⟩, by vjl_lia, by vjl_lia⟩
    have hclk : clok (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) := by
      refine ⟨⟨?_, ?_⟩, inflate_counts!_post₃.symm.trans hroom2⟩
      · show 0 ≤ (8 * (ip0 - 1) - cnt0 - 3) + 17 + 3 * sncode (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3)
        vjl_lia
      · show (8 * (ip0 - 1) - cnt0 - 3) + 17 + 3 * sncode (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) ≤ 8 * ((List.take nin.toNat buf).length : Int)
        rw [hd]; vjl_lia
    have hlok : lensok (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) := by
      refine ⟨?_, ?_⟩
      · show sdynend (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) ≥ 0
        rw [hend, he]; vjl_lia
      · show sdynlen (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) 256 ≠ 0
        rw [← h257]; exact h0
    have hen : sdynend (List.take nin.toNat buf) (8 * (ip0 - 1) - cnt0 - 3) = 8 * (i3 - 1) - c3 := by rw [hend, he]
    refine ⟨hw3, hi3, by vjl_lia, by vjl_lia, ?_, ?_, hsz, hclk, hlok, hen,
      fun k k0 k1 => ⟨by rw [hdl k]; exact hv k k0 k1, hsm k k0 k1⟩⟩
    all_goals first | trivial | rfl
  vjl_at "inflate_dynamic!.entry.overflow" =>
    try (
      have hst : st = 0 := by vjl_lia
      obtain ⟨hw3, hi3, hmono, _, _⟩ := inflate_lens!_post₃ hst
      have := hw3.high; have := hw3.low; have := hw3.start)
  all_goals first
    | exact i64_in (by vjl_lia) (by vjl_lia)
    | exact u64_in (by vjl_lia) (by vjl_lia)
    | (constructor <;> vjl_lia)
    | (first | assumption | exact Ne.symm (by assumption))
    | (simp only [Obl]; decide)
    | (simp only [Obl, IntTy.max, IntTy.signed, IntTy.bits, if_true]; norm_num)

end Inflate
