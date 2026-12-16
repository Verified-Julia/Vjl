# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function flags(n::Int64)
    @requires 1 <= n <= 10
    @ensures result == n
    v = Vector{Tuple{Int64,Bool}}(undef, n)
    for i in 1:n
        v[i] = (i, true)
    end
    return v[n][1]
end
