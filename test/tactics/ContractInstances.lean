import Gen.ContractInstances
import Vjl.Proof.Logic.Verify

open Vjl Vjl.Logic

namespace ContractInstances

vjl_program

theorem verified : Claims := by vjl_verify grind

end ContractInstances
