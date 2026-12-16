# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function clear_first(v::Vector{Int64})
    @requires !isempty(v)
    @ensures true
    v[1] = 0
    return nothing
end
