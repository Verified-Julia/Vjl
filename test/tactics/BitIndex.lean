import Gen.BitIndex
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

set_option Elab.async false

namespace BitIndex

vjl_spec pair_entry

vjl_program

theorem obligations : pair_entry.entry.Obligations := by vjl_auto2

theorem verified : Claims := by vjl_verify

end BitIndex
