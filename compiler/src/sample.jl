# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function sample(v::Vector{Int64}, n::Int64, b::BigInt)
    @requires 0 <= n <= length(v) && length(v) + n <= typemax(Int64)
    @modifies v
    @ensures true
    s = b
    for i in 1:n
        @invariant true
        @decreases n - i
        s += v[i]
    end
    k = 0
    while k < n && !isempty(v)
        @invariant true
        @decreases n - k
        k += 1
        push!(v, k)
    end
    return (s, k)
end
