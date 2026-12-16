# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function find(v::Vector{Int64}, x::Int64)
    @ensures (result == 0 && !any(k -> v[k] == x, 1:length(v))) || (1 <= result <= length(v) && v[result] == x)
    for i in 1:length(v)
        @invariant all(k -> v[k] != x, 1:i-1)
        @decreases length(v) - i
        if v[i] == x
            return i
        end
    end
    return 0
end
