import Gen.DictionaryMissingKey
import Vjl.Proof.Logic.Verify

open Vjl

namespace DictionaryMissingKey

vjl_program

theorem verified : Claims := by
  vjl_verify
  all_goals simp_all [Logic.Obl]

end DictionaryMissingKey
