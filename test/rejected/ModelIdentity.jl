# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

mutable struct Ring
    id::Int64
end
make_ring(n::Int64) = Ring(n)

@model Ring Nothing

@library function make_ring(n::Int64)::Ring
    @ensures true
end

function pick(b::Bool, n::Int64)
    @ensures result == 0
    x = b ? make_ring(n) : nothing
    return x === nothing ? 0 : 1
end
