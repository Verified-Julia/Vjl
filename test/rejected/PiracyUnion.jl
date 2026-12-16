# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Marker end

Base.add_sum(a::Union{Int64,Marker}, b::Int64) = 0

function pair_sum(v::Vector{Int64})
    @requires length(v) == 2 && v[1] == 1 && v[2] == 1
    @ensures result == 2
    return sum(v)
end
