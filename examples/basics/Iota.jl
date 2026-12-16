# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function iota(n::Int64)
    @requires 0 <= n <= 1000
    @ensures length(result) == n && all(k -> result[k] == k, 1:n)
    v = Vector{Int64}(undef, n)
    i = 1
    while i <= n
        @invariant 1 <= i <= n && length(v) == n && all(k -> v[k] == k, 1:i-1)
        @decreases n - i
        v[i] = i
        i += 1
    end
    return v
end
