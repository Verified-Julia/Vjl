# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Coeffs
    c::Vector{BigInt}
end

coefficient_count(p::Coeffs) = length(p.c)

@model Coeffs Vector{BigInt}

"""
    coefficient_count(p)

The number of coefficients of `p`.
"""
@library function coefficient_count(p::Coeffs)::Int64
    @ensures result == length(p)
end

scale(x::Int64) = 3 * x

@library function scale(x::Int64)::Int64
    @requires -1000 <= x <= 1000
    @ensures result == 3 * x
end

"""
    twice(x)

Twice `x`, in the integers.
"""
@spec twice(x::Int64) = 2 * x

"""
    row_count(p)

The number of coefficients of `p`.
"""
function row_count(p::Coeffs)
    @ensures result == length(p)
    return coefficient_count(p)
end

function tripled(x::Int64)
    @requires 0 <= x <= 10
    @ensures 0 <= result <= 30
    return scale(x)
end

function sumto(n::Int64)
    @requires 0 <= n < 2^31
    @ensures result == n * (n + 1) ÷ 2
    s = 0
    for i in 1:n
        @invariant s == (i - 1) * i ÷ 2
        @decreases n - i
        s += i
    end
    return s
end

function bump!(v::Vector{Int64})
    @modifies v
    @requires length(v) >= 1 && 0 <= v[1] < typemax(Int64)
    @ensures length(v) == length(old(v)) && v[1] == old(v)[1] + 1 && all(k -> k == 1 || v[k] == old(v)[k], 1:length(v))
    v[1] += 1
    return nothing
end

function double(x::T) where {T <: Signed}
    @requires -1000 <= x <= 1000
    @ensures result == twice(Int64(x))
    return x + x
end

@instance double(::Int64)
@instance double(::Int32)
