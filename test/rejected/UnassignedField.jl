# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct Lazy
    n::Int64
    cache::Vector{Int64}
    Lazy(n::Int64) = new(n)
end
function size_of(x::Lazy)
    @ensures result == 0
    return length(x.cache)
end
