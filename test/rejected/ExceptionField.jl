# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function failed_index(v::Vector{Int64}, i::Int64)
    @requires i < typemax(Int64)
    @ensures result == (1 <= i <= length(v) ? v[i] : i + 1)
    try
        return v[i]
    catch e
        e isa BoundsError || return 0
        return (e.i::Tuple{Int64})[1]
    end
end
