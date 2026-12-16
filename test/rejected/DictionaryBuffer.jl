# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function replace_and_read!(d::Dict{Int64,Int64}, k::Int64, x::Int64, v::Vector{Int64}, i::Int64)
    @requires 1 <= i <= length(v)
    @modifies d
    @ensures result == old(v)[i]
    d[k] = x
    return v[i]
end
