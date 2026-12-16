# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function walk(v::Vector{Int64}, k::Int64)
    @decreases v[k]
    return k <= 0 ? true : walk(v, k - 1)
end

function always(v::Vector{Int64})
    @ensures walk(v, 0)
    return 0
end
