# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function inspect_buffer(v::Vector{Int64})
    push!(v, 0)
    return pop!(v)
end

@library function inspect_buffer(v::Vector{Int64})::Int64
    @ensures result == 0
end

function inspect_shared_buffer!(v::Vector{Int64})
    @requires length(v) == 4
    @modifies v
    @ensures result == 9
    a = reshape(v, 2, 2)
    inspect_buffer(v)
    v[1] = 9
    return a[1, 1]
end
