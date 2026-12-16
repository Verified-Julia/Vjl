# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Box
    x::Any
end
kind(x::Vector{Int64}) = 1
kind(x) = 2
unbox(b::Box) = kind(b.x)
function choose(v::Vector{UInt64})
    @ensures result == 1
    return unbox(Box(v))
end
