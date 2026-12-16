# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const threshold = 3
const ceiling = 3
res = nothing

module ReadingCache
using VJL: @ensures, @spec

threshold::Int64 = 11
const ceiling = 7
current() = threshold

@spec function clipped_reading(x::Int64)
    return min(x, ceiling)
end

function clipped(x::Int64)
    @ensures result == clipped_reading(x)
    return min(x, ceiling)
end
end

function reference_reading()
    @ensures result == threshold
    global res = nothing
    return threshold
end

function cached_reading()
    @ensures true
    return ReadingCache.current()
end

function bounded_reading(x::Int64)
    @ensures result == min(x, 7)
    return ReadingCache.clipped(x)
end

recorded_value(a::Int64, b::Int64, c::Int64, d::Int64) = d

@library function recorded_value(args::Int64, heap::Int64, heap0::Int64, res::Int64)::Int64
    @ensures result == res
end

function last_reading(x::Int64)
    @ensures result == x
    return recorded_value(x, x, x, x)
end
