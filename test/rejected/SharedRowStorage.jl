# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function write_through_shallow_copy!(rows::Vector{Vector{Int64}}, x::Int64)
    @requires length(rows) == 2 && !isempty(rows[1]) && !isempty(rows[2])
    @ensures result == rows[2][1]
    saved = rows[2][1]
    work = copy(rows)
    work[1][1] = x
    return saved
end
