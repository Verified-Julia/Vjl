# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct P{T}
    x::T
end
kind(p::P{Int64}) = 1
kind(p::P{Bool}) = 2
function choose(b::Bool)
    @ensures result == 2
    x = b ? P{Int64}(1) : P{Bool}(true)
    return kind(x)
end
