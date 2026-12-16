import Inflate.Program
import Inflate.Stored

open Vjl Vjl.Logic

namespace Inflate

set_option maxHeartbeats 400000 in
theorem inflate_stored!.proof : inflate_stored!.Obligations := by
  vjl_auto2 keep
  all_goals
    have a7 : IntTy.i64.wrap (BitOp.apply .i64 .and cnt0 7) = cnt0 % 8 :=
      and_low_i64 cnt0 pre₄ (by vjl_lia) 3 (by vjl_lia) 7 (by norm_num)
    simp only [a7] at *
    have a3 : IntTy.i64.wrap (BitOp.apply .i64 .ashr (cnt0 - cnt0 % 8) 3) = (cnt0 - cnt0 % 8) / 8 := by
      rw [ashr_i64 _ _ (by vjl_lia) (by vjl_lia) (by vjl_lia) (by vjl_lia)]; rfl
    simp only [a3] at *
  all_goals
    have hia : ip0 - (cnt0 - cnt0 % 8) / 8 - 1 = (8 * (ip0 - 1) - cnt0 + 7) / 8 := by vjl_lia
  all_goals try (
    rename StoredLoop _ _ _ _ _ _ _ _ _ => hl
    have hbl := hl.bl
    have hlen := hl.len_eq
    have hipn := hl.ipn
    have hoph := hl.oph
    have hip := hl.ip1
    have hlo := hl.low
    have hhi := hl.high
    have hnn := hl.nin0
    have hnl' := hl.ninl
    have hopl := hl.opl)
  case «inflate_stored!.loop1.inv.loop1» => exact stored_step hl (by with_reducible assumption)
  case «inflate_stored!.loop1.post(_,_,0)» =>
    have hkl : k = len := by vjl_lia
    subst hkl
    have hadv := hl.adv
    refine ⟨hlen, hl.input, by simp, fun _ => ⟨hl.st1, hl.st2.symm, by rw [hl.st3], by vjl_lia, by vjl_lia, by vjl_lia, ?_⟩,
      fun h => absurd rfl h⟩
    rw [hl.st4, hl.st3]
    exact hl.out
  all_goals try (
    have hnl : nin ≤ (buf.length : Int) := by with_reducible assumption)
  case «inflate_stored!.entry.post(_,op0,-1)» =>
    refine ⟨trivial, trivial, by simp, fun h => absurd h (by decide), fun _ hq => Or.inl ?_⟩
    have h3 : nin < ip0 - (cnt0 - cnt0 % 8) / 8 + 3 := by with_reducible assumption
    exact stored_short buf nin _ _ pre₁ hnl pre₈ hq hia h3
  all_goals try (
    have h3 : ¬nin < ip0 - (cnt0 - cnt0 % 8) / 8 + 3 := by with_reducible assumption
    have r0 := byte_rng buf buf_elems (ip0 - (cnt0 - cnt0 % 8) / 8) (by vjl_lia) (by vjl_lia)
    have r1 := byte_rng buf buf_elems (ip0 - (cnt0 - cnt0 % 8) / 8 + 1) (by vjl_lia) (by vjl_lia)
    have r2 := byte_rng buf buf_elems (ip0 - (cnt0 - cnt0 % 8) / 8 + 2) (by vjl_lia) (by vjl_lia)
    have r3 := byte_rng buf buf_elems (ip0 - (cnt0 - cnt0 % 8) / 8 + 3) (by vjl_lia) (by vjl_lia)
    have bp1 := byte_pair _ _ r0.1 r0.2 r1.1 r1.2
    have bp2 := byte_pair _ _ r2.1 r2.2 r3.1 r3.2
    try simp only [bp1, bp2] at *
    have SO := stored_ok buf nin (8 * (ip0 - 1) - cnt0) _ buf_elems pre₁ hnl pre₈ hia (by vjl_lia) _ _ rfl rfl)
  case «inflate_stored!.entry.inv.loop1» =>
    have e1 : (buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8)⟧ + 256 * buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 1⟧) + (buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 2⟧ + 256 * buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 3⟧) = 65535 := by with_reducible assumption
    obtain ⟨a1, a2, a3, a4⟩ := SO.1 e1 (by vjl_lia)
    refine ⟨a1, by rw [a2], a3, a4, rfl, rfl, pre₁, hnl, le_rfl, by vjl_lia, by vjl_lia, by vjl_lia, pre₉, by vjl_lia, pre₃, by vjl_lia, ?_⟩
    rw [add_zero]
    simp [storedOut, irange]
  all_goals first
    | exact i64_in (by vjl_lia) (by vjl_lia)
    | (constructor <;> lia)
    | (rw [hlen]; constructor <;> vjl_lia)
    | (simp only [Measure.Lt, Measure.lt, Measure.maxLength, List.length]; refine ⟨by decide, ?_⟩; vjl_lia)
    | (have := r0; have := r1; have := r2; have := r3; exact i64_in (by vjl_lia) (by vjl_lia))
    | (refine ⟨trivial, trivial, by simp, fun h => absurd h (by decide), fun _ _ => ?_⟩
       first
         | exact Or.inl (SO.2 (fun h => by
             first
               | (have : ¬((buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8)⟧ + 256 * buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 1⟧) + (buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 2⟧ + 256 * buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 3⟧) = 65535) := by with_reducible assumption
                  exact this h.1)
               | (have : nin < (ip0 - (cnt0 - cnt0 % 8) / 8) + 4 + (buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8)⟧ + 256 * buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 1⟧) - 1 := by with_reducible assumption
                  vjl_lia)))
         | (have hcap : (buf.length : Int) < op0 + (buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8)⟧ + 256 * buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 1⟧) - 1 := by with_reducible assumption
            have e1 : (buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8)⟧ + 256 * buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 1⟧) + (buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 2⟧ + 256 * buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 3⟧) = 65535 := by with_reducible assumption
            have e2 : ¬nin < (ip0 - (cnt0 - cnt0 % 8) / 8) + 4 + (buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8)⟧ + 256 * buf⟦(ip0 - (cnt0 - cnt0 % 8) / 8) + 1⟧) - 1 := by with_reducible assumption
            obtain ⟨a1, a2, a3, a4⟩ := SO.1 e1 (by vjl_lia)
            exact Or.inr ⟨a1, by rw [a3]; vjl_lia⟩))
    | skip

end Inflate
