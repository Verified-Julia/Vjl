# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJL.Spec

@spec function triangle(n::Int64)
    @decreases n
    return n <= 0 ? 0 : n + triangle(n - 1)
end

@spec low_bit(x::Int64) = bit(x, 0)

"""
    add(a, b)

The sum of two machine integers.
"""
function add(a::Int64, b::Int64)
    @ensures result == a + b
    return a + b
end

function sumto(n::Int64)
    @requires 0 <= n <= 1000
    @ensures result == triangle(n)
    s = 0
    i = 1
    while i <= n
        @invariant 1 <= i <= n + 1 && s == triangle(i - 1)
        @decreases n + 1 - i
        s += i
        i += 1
    end
    return s
end

#> triangle(4)
#> add(2, 3)
#> add(typemax(Int64), 1)
#> low_bit(7)
