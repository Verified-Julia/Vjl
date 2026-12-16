# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function stride_fill!(tab::Vector{Int64}, r::Int64, l::Int64, v::Int64)
    @modifies tab
    @requires 0 <= l <= 30 && 0 <= r < 2^l && length(tab) <= 2^40
    @ensures length(tab) == length(old(tab)) &&
             all(t -> tab[t + 1] == (mod(t, 2^l) == r ? v : old(tab)[t + 1]), 0:length(tab) - 1)
    step = 1 << (l % UInt8)
    j = r
    while j < length(tab)
        tab[j + 1] = v
        j += step
    end
    return nothing
end
