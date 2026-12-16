# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function write_last_column!(v::Vector{Int64}, x::Int64)
    @requires length(v) == 6
    @modifies v
    @ensures result == x && v[5] == x && v[4] == old(v)[4]
    a = reshape(v, 2, 3)
    b = reshape(a, 3, 2)
    a[1, 3] = x
    return b[2, 2]
end

function resize_fresh_buffer(x::Int64)
    @ensures result == x
    a = fill(x, 1, 1)
    v = Int64[]
    push!(v, a[1, 1])
    return pop!(v)
end
