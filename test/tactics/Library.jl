# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@library function Base.isqrt(x::Int64)::Int64
    @requires x >= 0
    @ensures result >= 0 && result * result <= x && x < (result + 1) * (result + 1)
end

@library function Base.push!(v::Vector{Int64}, x::Int64)::Vector{Int64}
    @modifies v
    @requires length(v) < 1000
    @ensures v == [old(v); x] && result == v
end

function root_floor(x::Int64)
    @requires x >= 0
    @ensures result * result <= x
    return isqrt(x)
end
