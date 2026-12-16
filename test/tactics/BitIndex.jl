# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function pair_entry(i::Int64, j::Int64, x::Int64, y::Int64, lim::Int64, add::UInt64, cf::UInt64, lenf::UInt64,
                    dd::Vector{UInt64}, ee::Vector{Int64})
    @requires 0 <= i < 2048 && 0 <= j < 2048 && 0 <= x < 32 && 0 <= y < 32
    kk = ((i >> (x % UInt8)) & 255) + 1
    jj = ((j >> (y % UInt8)) & 255) + 1
    kk <= length(ee) && kk <= length(dd) && jj <= length(ee) || return lenf
    @inbounds v = ee[kk] <= lim ? dd[kk] + add : (ee[jj] <= lim ? cf : lenf)
    return v
end
