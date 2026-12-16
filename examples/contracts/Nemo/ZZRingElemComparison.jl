# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@library function Base.cmp(a::ZZRingElem, b::ZZRingElem)::Int32
    @ensures (result < 0) == (a < b) && (result == 0) == (a == b)
end

@library function Base.cmp(a::ZZRingElem, b::Int64)::Int64
    @ensures (result < 0) == (a < b) && (result == 0) == (a == b)
end

@library function Base.cmp(a::ZZRingElem, b::UInt64)::Int64
    @ensures (result < 0) == (a < b) && (result == 0) == (a == b)
end
