# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function failed_array(v::Vector{Int64}, i::Int64)
    @ensures result == (1 <= i <= length(v) ? 0 : 2)
    try
        v[i]
        return 0
    catch e
        e isa BoundsError || return -1
        return e.a isa Int64 ? 2 : 1
    end
end
