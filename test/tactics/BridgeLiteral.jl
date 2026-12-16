# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function bounded_index(buf::Vector{UInt8}, n::Int64)
    @requires 0 <= n && n <= length(buf) && length(buf) < 2^56
    @ensures result == n
    return n
end
