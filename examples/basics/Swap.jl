# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function swap!(v::Vector{Int64}, i::Int64, j::Int64)
    @modifies v
    @requires 1 <= i <= length(v) && 1 <= j <= length(v)
    @ensures length(v) == length(old(v)) && v[i] == old(v)[j] && v[j] == old(v)[i] &&
             all(k -> k == i || k == j || v[k] == old(v)[k], 1:length(v))
    t = v[i]
    v[i] = v[j]
    v[j] = t
    return nothing
end
