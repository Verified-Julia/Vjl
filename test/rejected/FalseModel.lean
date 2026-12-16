import Gen.FalseModel
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace FalseModel

vjl_model double => fun x => 3 * x

vjl_spec triple
vjl_program

theorem verified : Claims := by vjl_verify

end FalseModel
