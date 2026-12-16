# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Pair2
    a::Vector{Int64}
    b::Vector{Int64}
end

function zero_a!(p::Pair2)
    @modifies p
    @requires 1 <= length(p.a) && 1 <= length(p.b)
    @ensures p.a[1] == 0 && p.b[1] == old(p).b[1]
    p.a[1] = 0
    return nothing
end
