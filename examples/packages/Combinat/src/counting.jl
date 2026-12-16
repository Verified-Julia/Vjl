# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

"""
    factorial_big(n)

`n!` as a `BigInt`.
"""
function factorial_big(n::Int64)
    @requires n >= 0
    @ensures result == fact_spec(big(n))
    @decreases n
    n == 0 && return big(1)
    return n * factorial_big(n - 1)
end

"""
    triangular(n)

The sum `1 + 2 + ... + n`.
"""
function triangular(n::Int64)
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

"""
    midpoint(lo, hi)

The point halfway from `lo` to `hi`, rounded towards `lo`, computed without overflow.
"""
function midpoint(lo::T, hi::T) where {T <: Signed}
    @requires lo <= hi && hi - lo <= typemax(T)
    @ensures lo <= result <= hi && result == lo + div(hi - lo, 2)
    return lo + (hi - lo) ÷ T(2)
end

@instance midpoint(::Int32, ::Int32)
@instance midpoint(::Int64, ::Int64)
