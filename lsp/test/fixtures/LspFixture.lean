import Gen.LspFixture
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace LspFixture

vjl_program

theorem verified : Claims := by
  vjl_verify

end LspFixture
