# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function count_to(n::Int64)
    @requires 0 <= n <= 100
    @ensures result == n
    i = 0
    while i < n
        @invariant 0 <= i < n
        @decreases n - i
        i += 1
    end
    return i
end

function count_second(p::Tuple{Int64,Int64})
    @requires 0 <= p[2] <= 100
    @ensures result == p[2]
    i = 0
    while i < p[2]
        @invariant 0 <= i < p[2]
        @decreases p[2] - i
        i += 1
    end
    return i
end
