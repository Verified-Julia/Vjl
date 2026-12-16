# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function grow_and_shrink!(a::Vector{Int64}, x::Int64)
    @requires length(a) < typemax(Int64)
    @ensures result == x
    push!(a, x)
    return pop!(a)
end
