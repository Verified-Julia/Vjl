# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include("../contracts/Nemo/ZZRingElem.jl")

function round_quotient(::Type{ZZRingElem}, a::ZZRingElem, b::ZZRingElem)
  @requires b != 0
  @ensures 2 * abs(result * b - a) <= abs(b) &&
           (2 * abs(result * b - a) < abs(b) || abs(result * b) > abs(a))
  s = sign(a) * sign(b)
  bs = abs(b)
  as = abs(a)
  r = s * Nemo.div(2 * as + bs, 2 * bs)
  return r
end
