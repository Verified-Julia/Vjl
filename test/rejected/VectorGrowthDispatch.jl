# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function grow_dispatched_caught!(a::Vector{Int64}, take_wide::Bool, x::Int64, narrow::Int8)
    @modifies a
    @requires take_wide && length(a) < typemax(Int64)
    @ensures result
    item = take_wide ? x : narrow
    try
        push!(a, item)
        return true
    catch
        return false
    end
end
