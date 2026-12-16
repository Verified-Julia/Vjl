# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function pick(t::Tuple{Vector{Int64},Vector{Int64}}, i::Int64)
    @requires 1 <= i <= length(t[1]) && i <= length(t[2])
    @ensures result == t[1][i]
    return t[2][i]
end
