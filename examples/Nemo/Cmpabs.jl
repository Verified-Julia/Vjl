# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function cmpabs(a::Int, b::Int)
  @requires typemin(Int) < a && typemin(Int) < b
  @ensures result == (abs(old(a)) > abs(old(b)) ? 1 : (abs(old(a)) == abs(old(b)) ? 0 : -1))
  a = abs(a)
  b = abs(b)
  if a > b
    return 1
  elseif a == b
    return 0
  else
    return -1
  end
end
