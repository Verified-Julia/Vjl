# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

import SparseArrays

function extend!(rows::Vector{Vector{BigInt}}, x::Vector{BigInt}, a::BigInt, n::Int64)
    if n > 0
        push!(x, a)
        extend!(rows, x, a, n - 1)
    end
    return true
end

function extend_literals(rows::Vector{Vector{BigInt}}, a::BigInt)
    @ensures result == 3
    x = BigInt[]
    y = BigInt[a]
    extend!(rows, x, a, 1)
    extend!(rows, y, a, 1)
    return length(x) + length(y)
end

function append_scalar(x::Vector{BigInt}, a::BigInt)
    @requires length(x) < div(typemax(Int64) - 2, 8)
    @ensures result == [x; a]
    return [x; a]
end
