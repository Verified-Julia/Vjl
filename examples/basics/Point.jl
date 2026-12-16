# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Point
    x::Int64
    y::Int64
end

mutable struct Counter
    count::Int64
end

function flip(p::Point)
    @ensures result == Point(p.y, p.x)
    return Point(p.y, p.x)
end

function bump!(c::Counter, p::Point)
    @modifies c
    @requires 0 <= c.count < 1000 && 0 <= p.x < 1000
    @ensures c.count == old(c).count + p.x && result == c.count
    c.count += p.x
    return c.count
end
