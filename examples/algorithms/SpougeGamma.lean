import SpougeGamma.Execution

namespace SpougeGamma

open Vjl Vjl.Logic

theorem verified : Claims := by
  vjl_verify [half_contract, interval_contract]

end SpougeGamma
