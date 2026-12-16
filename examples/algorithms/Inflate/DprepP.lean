import Inflate.FastSem

open Vjl Vjl.Logic

namespace Inflate

theorem dprep_set (xs dt : List Int) (f : Int → Int) (k v : Int) (hk0 : 0 ≤ k) (hk : k + 1 ≤ xs.length)
    (hold : ∀ j : Nat, (j : Int) < k → xs⟦(j : Int) + 1⟧ = f dt⟦(j : Int) + 1⟧) (hv : v = f dt⟦k + 1⟧) :
    ∀ j : Nat, (j : Int) < k + 1 → xs⟦k + 1 ↦ v⟧⟦(j : Int) + 1⟧ = f dt⟦(j : Int) + 1⟧ := by
  intro j hj
  rw [idx_iset (by vjl_lia) hk (by vjl_lia)]
  by_cases h : (j : Int) + 1 = k + 1
  · rw [if_pos h, hv, h]
  · rw [if_neg h]; exact hold j (by vjl_lia)

theorem inflate_dprep!.proof : inflate_dprep!.Obligations := by
  vjl_auto2
  case «inflate_dprep!.loop1.post().3» =>
    exact ⟨dd_len, ee_len, dt_len, fun j hj => dd_eq j (by vjl_lia), fun j hj => ee_eq j (by vjl_lia)⟩
  all_goals
    have hg := u32_idx distab distab_elems (k + 1) (by vjl_lia) (by vjl_lia)
    obtain ⟨U1, U2, U3, U4, U5, U6, U7, U8⟩ := u32_ops _ hg.1 hg.2
    simp only [Obl, U1, U2, U3, U4, U5, U6, U7, U8] at *
  all_goals try vjl_unwrap
  all_goals first
    | exact dprep_set _ _ dD k _ low (by vjl_lia) dd_eq (by unfold dD; ring)
    | exact dprep_set _ _ dE k _ low (by vjl_lia) ee_eq (by unfold dE; split_ifs <;> vjl_lia)
    | (simp only [IntTy.InRange, IntTy.min, IntTy.max, IntTy.signed, IntTy.bits, Bool.false_eq_true, if_false]
       constructor <;> vjl_lia)

end Inflate
