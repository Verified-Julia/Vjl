# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@library function Base.Int64(a::ZZRingElem)::Int64
    @requires typemin(Int64) <= a <= typemax(Int64)
    @ensures result == a
end

@library function Base.UInt64(a::ZZRingElem)::UInt64
    @requires 0 <= a <= typemax(UInt64)
    @ensures result == a
end

@library function Base.mod(a::ZZRingElem, b::UInt64)::UInt64
    @requires b != 0
    @ensures result == mod(a, b)
end
