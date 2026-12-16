import Inflate.Program

open Vjl Vjl.Logic

namespace Inflate

theorem inflate_code!.proof : inflate_code!.Obligations := by
  vjl_auto2 keep
  all_goals
    have hLn : ((lens.take n.toNat).length : Int) = n := length_take_toNat lens n pre₆ pre₇
  all_goals try (first | assumption | exact Ne.symm (by assumption))
  case «inflate_code!.entry.post(0)» =>
    refine ⟨inflate_table!_post₁, inflate_sort!_post₁, inflate_counts!_post₁, inflate_sort!_post₂, inflate_sort!_post₃, by simp, fun _ => ⟨?_, ⟨fun l h1 h2 => inflate_counts!_post₂ l (by vjl_lia) (by vjl_lia), inflate_sort!_post₄⟩⟩,
      fun _ => rfl, fun hd => ⟨fun _ => ?_, fun _ => rfl⟩⟩
    · exact mk_symtabs _ _ _ _ kind tb (by rw [inflate_table!_post₁, pre₁]) inflate_table!_post₂ inflate_counts!_post₁ inflate_counts!_post₂ (by rw [hLn, inflate_sort!_post₁]; vjl_lia) (by vjl_lia)
        (by rw [inflate_sort!_post₁]; vjl_lia) inflate_sort!_post₃
    · have hr2 : res = true := by with_reducible assumption
      rw [hr2] at inflate_usable_post; exact of_decide_eq_true inflate_usable_post.symm
  case «inflate_code!.entry.post(0).2» =>
    refine ⟨inflate_table!_post₁, inflate_sort!_post₁, inflate_counts!_post₁, inflate_sort!_post₂, inflate_sort!_post₃, by simp, fun _ => ⟨?_, ⟨fun l h1 h2 => inflate_counts!_post₂ l (by vjl_lia) (by vjl_lia), inflate_sort!_post₄⟩⟩,
      fun _ => rfl, fun hd => ?_⟩
    · exact mk_symtabs _ _ _ _ kind tb (by rw [inflate_table!_post₁, pre₁]) inflate_table!_post₂ inflate_counts!_post₁ inflate_counts!_post₂ (by rw [hLn, inflate_sort!_post₁]; vjl_lia) (by vjl_lia)
        (by rw [inflate_sort!_post₁]; vjl_lia) inflate_sort!_post₃
    · have hdf : ¬dyn = true := by with_reducible assumption
      exact absurd hd hdf
  all_goals first
    | exact ⟨⟨by first | assumption | exact Ne.symm (by assumption), trivial⟩, pre₄, pre₆, pre₇, by vjl_lia, pre₁₁⟩
    | (refine ⟨⟨?_, ?_, ?_, ?_, ?_, ?_, trivial⟩, pre₅, inflate_counts!_post₁, pre₆, pre₇, pre₈, by vjl_lia, pre₁₁, inflate_counts!_post₂, pre₁₂⟩
       all_goals first | assumption | exact Ne.symm (by assumption))
    | exact ⟨⟨trivial, trivial, trivial⟩, pre₁, pre₂, pre₃, inflate_counts!_post₁,
        fun l h1 h2 => by rw [inflate_counts!_post₂ l h1 h2]; have := hcount_le (lens.take n.toNat) l; constructor <;> vjl_lia,
        by have := startC_le_len (lens.take n.toNat) count' inflate_counts!_post₂; rw [inflate_sort!_post₁]; vjl_lia, by rw [inflate_sort!_post₁]; vjl_lia, inflate_sort!_post₃, pre₁₃, pre₁₄⟩
    | (refine ⟨rfl, rfl, inflate_counts!_post₁, pre₅, pre₁₂, by simp, fun h => absurd h (by decide), fun hd => ?_,
         fun _ => ⟨fun h => absurd h (by decide), fun hu => ?_⟩⟩
       · have : dyn = true := by with_reducible assumption
         rw [hd] at this; exact absurd this (by decide)
       · have hr2 : ¬res = true := by with_reducible assumption
         rw [inflate_usable_post] at hr2; exact absurd (decide_eq_true hu) hr2)

end Inflate
