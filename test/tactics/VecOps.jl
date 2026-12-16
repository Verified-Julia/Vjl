# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function zeros_len(n::Int64)
    @requires 0 <= n && n <= 1000
    @ensures result == n
    v = zeros(Int64, n)
    return length(v)
end

function pop_last(v::Vector{Int64})
    @requires length(v) >= 1
    @modifies v
    @ensures result == old(v)[length(old(v))] && length(v) == length(old(v)) - 1
    return pop!(v)
end
