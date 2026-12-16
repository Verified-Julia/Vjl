# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function unwritten_slot(n::Int64)
    @requires 2 <= n <= 10
    @ensures result == 0
    v = Vector{Tuple{Int64,Float64}}(undef, n)
    v[1] = (7, 1.0)
    return v[2][1]
end
