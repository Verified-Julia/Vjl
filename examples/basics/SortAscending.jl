# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec occurrences(xs::Vector{Int64}, x::Int64) = count(y -> y == x, xs)

function sort_values!(v::Vector{Int64})
    @modifies v
    @ensures result == v && length(v) == length(old(v)) &&
             all(i -> v[i] <= v[i + 1], 1:length(v) - 1) &&
             all(x -> occurrences(v, x) == occurrences(old(v), x), old(v))
    return sort!(v)
end
