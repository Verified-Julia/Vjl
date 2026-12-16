# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function byte_at(d::Vector{UInt8}, i::Int64)
    @requires 1 <= i <= length(d)
    Int64(d[i])
end

function first_or_zero(d::Vector{UInt8})
    @requires byte_at(d, 0) == 0
    return isempty(d) ? 0 : Int64(d[1])
end
