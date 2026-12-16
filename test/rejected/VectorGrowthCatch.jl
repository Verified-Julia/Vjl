# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function grow_caught!(a::Vector{Int64})
    @modifies a
    @requires length(a) < typemax(Int64)
    @ensures result
    try
        push!(a, 0)
    catch
        return false
    end
    return true
end
