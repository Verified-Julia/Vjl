# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include("../contracts/Nemo/ZZRingElem.jl")
include("../contracts/Nemo/ZZRingElemComparison.jl")
include("../contracts/Nemo/ZZMatrix.jl")

@spec diagonal_prefix(x::Vector{BigInt}, y::BigInt, k::BigInt) =
    all(i -> x[2 + (i-1)*x[2] + i] == y, big(1):k)

@spec row_prefix(x::Vector{BigInt}, i::BigInt, k::BigInt) =
    all(j -> j == i || x[2 + (i-1)*x[2] + j] == 0, big(1):k)

@spec rows_prefix(x::Vector{BigInt}, k::BigInt) =
    all(i -> row_prefix(x, i, x[2]), big(1):k)

function scalar_matrix(x::ZZMatrix, y::Integer)
  @requires matrix_encoding(x)
  @ensures result == (diagonal_prefix(x, big(y), min(x[1], x[2])) && rows_prefix(x, x[1]))
  for i = 1:min(nrows(x), ncols(x))
    if x[i, i] != y
      return false
    end
  end
  for i = 1:nrows(x)
    for j = 1:ncols(x)
      if i != j && !iszero(x[i, j])
        return false
      end
    end
  end
  return true
end

@instance scalar_matrix(::ZZMatrix, ::Int64)
