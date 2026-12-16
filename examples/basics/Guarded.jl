# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

scaled(x::Int64; by::Int64 = 2) = x * by
total(xs::Int64...) = xs[1] + xs[2] + xs[3]

function guarded(v::Vector{Int64}, n::Int64)
    @modifies v
    @requires 1 <= n <= 1000 && length(v) < 1000
    @ensures result == 10n && v == [old(v); n; 0]
    add = x -> x + n
    try
        push!(v, n)
    finally
        push!(v, 0)
    end
    return total(scaled(n; by = 3), scaled(n), add(4 * n), 6)
end
