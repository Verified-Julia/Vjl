import Gen.Dictionary
import Vjl.Proof.Logic.Verify

open Vjl

namespace Dictionary

vjl_program

theorem verified : Claims := by
  vjl_verify
  all_goals try (by_cases same : key = other <;> try have swapped := Ne.symm same)
  all_goals simp_all [Logic.Obl, Contract.present, IntDict.get_of_missing] <;> decide

end Dictionary
