# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Box
    x::Union{Vector{Int64},Int64}
end
both(x::Vector{Int64}, y) = 1
both(x, y::Vector{Int64}) = 2
pair(a::Box, b::Box) = both(a.x, b.x)
function choose(v::Vector{Int64}, b::Bool)
    @ensures result == 2
    x = b ? Box(v) : Box(1)
    return pair(x, Box(v))
end
