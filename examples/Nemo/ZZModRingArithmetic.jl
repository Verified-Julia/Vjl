# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include("../contracts/Nemo/ZZRingElem.jl")
include("../contracts/Nemo/ZZRingElemComparison.jl")
import Nemo: ZZModRing, ZZModRingElem, check_parent, modulus, data

@model ZZModRing Tuple{BigInt,UInt64}

@library function Nemo.modulus(R::ZZModRing)::ZZRingElem
    @ensures result == R[1]
end

@library function Nemo.check_parent(x::ZZModRingElem, y::ZZModRingElem)::Bool
    @requires x.parent[1] == y.parent[1]
    @ensures result
end

@library function Base.deepcopy(x::ZZModRingElem)::ZZModRingElem
    @ensures result.data == x.data && result.parent == x.parent
end

@spec reduced(x::ZZModRingElem) = 0 <= x.data < x.parent[1]

function zzmod_neg(x::ZZModRingElem)
  @requires reduced(x)
  @ensures result.parent == x.parent && reduced(result) && result.data == mod(-x.data, x.parent[1])
  if iszero(x)
    return deepcopy(x)
  else
    R = parent(x)
    return ZZModRingElem(modulus(R) - data(x), R)
  end
end

function zzmod_add(x::ZZModRingElem, y::ZZModRingElem)
  @requires x.parent[1] == y.parent[1] && reduced(x) && reduced(y)
  @ensures result.parent == x.parent && reduced(result) && result.data == mod(x.data + y.data, x.parent[1])
  check_parent(x, y)
  R = parent(x)
  n = modulus(R)
  d = data(x) + data(y) - n
  if d < 0
    return ZZModRingElem(d + n, R)
  else
    return ZZModRingElem(d, R)
  end
end

function zzmod_sub(x::ZZModRingElem, y::ZZModRingElem)
  @requires x.parent[1] == y.parent[1] && reduced(x) && reduced(y)
  @ensures result.parent == x.parent && reduced(result) && result.data == mod(x.data - y.data, x.parent[1])
  check_parent(x, y)
  R = parent(x)
  n = modulus(R)
  d = data(x) - data(y)
  if d < 0
    return ZZModRingElem(d + n, R)
  else
    return ZZModRingElem(d, R)
  end
end

function zzmod_eq(x::ZZModRingElem, y::ZZModRingElem)
  @requires x.parent[1] == y.parent[1]
  @ensures result == (x.data == y.data)
  check_parent(x, y)
  return data(x) == data(y)
end
