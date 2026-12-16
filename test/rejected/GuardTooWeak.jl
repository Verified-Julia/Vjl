# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec loose_next(d::Vector{UInt8}, i::Int64) = i <= length(d) ? Int64(d[i + 1]) : 0

function next_or_zero(d::Vector{UInt8}, i::Int64)
    @ensures result == loose_next(d, i)
    return 0 <= i < length(d) ? Int64(d[i + 1]) : 0
end
