# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function grow_buffer!(v::Vector{Int64}, value::Int64)
    push!(v, value)
    return nothing
end

function grow_after_reshape!(v::Vector{Int64})
    @requires length(v) == 4
    @modifies v
    @ensures result == v[1]
    a = reshape(v, 2, 2)
    grow_buffer!(v, 9)
    v[1] = 100
    return a[1, 1]
end
