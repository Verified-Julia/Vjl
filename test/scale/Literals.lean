import Gen.Literals
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace Literals

vjl_spec window
vjl_spec shifted
vjl_spec bounded

vjl_program

set_option maxHeartbeats 25000 in
theorem verified : Claims := by vjl_verify

end Literals
