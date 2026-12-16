# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module ZZUnits

using Nemo
using NemoContracts
using VJLContracts

export unit_inverse

"""
    unit_inverse(x)

The inverse of a unit of the integers, `1` or `-1`.
"""
function unit_inverse(x::ZZRingElem)
  @requires x == 1 || x == -1
  @ensures result * x == 1
  if isone(x)
    return ZZRingElem(1)
  elseif x == -1
    return ZZRingElem(-1)
  end
  iszero(x) && throw(DivideError())
  throw(ArgumentError("not a unit"))
end

end
