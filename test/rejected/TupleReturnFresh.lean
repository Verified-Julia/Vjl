import Gen.TupleReturnFresh
import Vjl.Proof.Logic.Verify

namespace TupleReturnFresh

vjl_spec with_length returns fresh
  ensures result.1 = words ∧ result.2.1 = words.length

vjl_program

theorem verified : Claims := by
  vjl_verify

end TupleReturnFresh
