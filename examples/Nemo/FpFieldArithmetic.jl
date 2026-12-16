# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo
import Nemo: fpField, fpFieldElem, check_parent, modulus, data

@model fpField Tuple{UInt64,UInt64}

@library function Nemo.modulus(R::fpField)::UInt64
    @ensures result == R[1]
end

@library function Nemo.check_parent(x::fpFieldElem, y::fpFieldElem)::Bool
    @requires x.parent == y.parent
    @ensures result
end

@library function Base.deepcopy(x::fpFieldElem)::fpFieldElem
    @ensures result.data == x.data && result.parent == x.parent
end

@spec reduced(x::fpFieldElem) = x.data < x.parent[1]

function fp_neg(x::fpFieldElem)
  @requires reduced(x)
  @ensures result.parent == x.parent && reduced(result) && result.data == mod(-x.data, x.parent[1])
  if iszero(x)
    return deepcopy(x)
  else
    R = parent(x)
    return fpFieldElem(modulus(R) - data(x), R)
  end
end

function fp_eq(x::fpFieldElem, y::fpFieldElem)
  @requires x.parent == y.parent
  @ensures result == (x.data == y.data)
  check_parent(x, y)
  return data(x) == data(y)
end
