# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

"""
    first_index(p, x)

The position that `p` maps to `x`. Unlike `Combinat.first_index`, it requires `x` to occur.
"""
function first_index(p::Vector{Int64}, x::Int64)
    @requires any(k -> p[k] == x, 1:length(p))
    @ensures 1 <= result <= length(p) && p[result] == x
    return Combinat.first_index(p, x)
end
