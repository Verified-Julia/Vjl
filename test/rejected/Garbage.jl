# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function garbage(n::Int64)
    @requires 1 <= n <= 10
    @ensures result == 0
    v = Vector{Int64}(undef, n)
    return v[1]
end
