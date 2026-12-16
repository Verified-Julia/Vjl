# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function divmod(a::Int64, b::Int64)
    @requires a >= 0 && b > 0
    @ensures a == result[1] * b + result[2] && 0 <= result[2] < b
    q = 0
    r = a
    while r >= b
        @invariant a == q * b + r && b <= r && q >= 0 && q + r <= a
        @decreases r
        r -= b
        q += 1
    end
    return (q, r)
end
