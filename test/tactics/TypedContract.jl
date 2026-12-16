# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Wide16
    lo::Int16
    hi::Int16
end

function pair_sum(p::Wide16)
    @ensures result == Int64(p.lo) + Int64(p.hi)
    return Int64(p.lo) + Int64(p.hi)
end

function first_byte(d::Vector{UInt8})
    @requires length(d) >= 1
    @ensures Int64(result) == Int64(d[1])
    return d[1]
end

function row_byte(m::Vector{Vector{UInt8}}, i::Int64, j::Int64)
    @requires 1 <= i <= length(m) && 1 <= j <= length(m[i])
    @ensures UInt16(result) == UInt16(m[i][j])
    return m[i][j]
end
