# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function stale_entry!(v::Vector{Int64})
    @modifies v
    @requires 1 <= length(v) <= 100 && v[1] == 0
    @ensures v[1] == 0
    i = 1
    while i <= length(v)
        @invariant 1 <= i <= length(v) && length(v) == length(old(v))
        @decreases length(v) - i
        v[i] = 1
        i += 1
    end
    return nothing
end
