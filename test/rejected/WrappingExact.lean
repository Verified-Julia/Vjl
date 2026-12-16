import Gen.WrappingExact
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace WrappingExact

vjl_spec wadd
vjl_wrapping wadd

vjl_program

theorem verified : Claims := by vjl_verify

end WrappingExact
