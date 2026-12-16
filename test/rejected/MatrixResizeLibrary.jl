# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function update_buffer!(v::Vector{Int64})
    push!(v, 9)
    return nothing
end

@library function update_buffer!(v::Vector{Int64})::Nothing
    @modifies v
    @ensures true
end

function update_shared_buffer!(v::Vector{Int64})
    @requires length(v) == 4
    @modifies v
    @ensures result == v[1]
    a = reshape(v, 2, 2)
    update_buffer!(v)
    v[1] = 100
    return a[1, 1]
end
