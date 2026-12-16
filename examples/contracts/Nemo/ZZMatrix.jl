# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@model ZZMatrix Vector{BigInt}

@spec matrix_encoding(g::Vector{BigInt}) =
    length(g) >= 2 && 0 <= g[1] <= typemax(Int64) && 0 <= g[2] <= typemax(Int64) &&
    length(g) == 2 + g[1]*g[2]

@library function Nemo.nrows(g::ZZMatrix)::Int64
    @requires matrix_encoding(g)
    @ensures result == g[1]
end

@library function Nemo.ncols(g::ZZMatrix)::Int64
    @requires matrix_encoding(g)
    @ensures result == g[2]
end

@library function Base.getindex(g::ZZMatrix, i::Int64, j::Int64)::ZZRingElem
    @requires matrix_encoding(g) && 1 <= i <= g[1] && 1 <= j <= g[2]
    @ensures result == g[2 + (i-1)*g[2] + j]
end
