import Gen.WrappingCallee
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace WrappingCallee

vjl_wrapping inner_add
vjl_spec outer

vjl_program

theorem verified : Claims := by vjl_verify

end WrappingCallee
