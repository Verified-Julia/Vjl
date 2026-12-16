# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Stack
    items::Vector{Int64}
    limit::Int64
end

function bump!(s::Stack, v::Vector{Int64})
    @modifies v
    @requires 1 <= length(v) && 1 <= length(s.items) && 0 <= v[1] < 1000
    @ensures s.items == old(s).items
    v[1] += 1
    return nothing
end
