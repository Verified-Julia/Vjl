import Gen.LibraryKeywords
import Vjl.Proof.Logic.Verify
open Vjl Vjl.Logic

namespace LibraryKeywords

vjl_program

theorem verified : Claims := by
  vjl_verify
  case «choose.entry.post(res)» => cases selected <;> simp_all [Obl]

end LibraryKeywords
