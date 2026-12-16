# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include("../contracts/Nemo/ZZRingElem.jl")
include("../contracts/Nemo/ZZRingElemDivrem.jl")
import Nemo: tdivrem, is_zero

function exact_quotient(x::ZZRingElem, y::ZZRingElem)
  @requires y != 0 && mod(x, y) == 0
  @ensures result * y == x
  iszero(y) && throw(DivideError())
  z, r = tdivrem(x, y)
  is_zero(r) || throw(ArgumentError("Not an exact division"))
  return z
end
