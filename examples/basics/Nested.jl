# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function entry(rows::Vector{Vector{Int64}}, i::Int64, j::Int64)
    @requires 1 <= i <= length(rows) && 1 <= j <= length(rows[i])
    @ensures result == rows[i][j]
    return rows[i][j]
end
