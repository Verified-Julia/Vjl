# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function publish_row!(rows::Vector{Vector{Int64}}, work::Vector{Int64})
    rows[1] = vec(reshape(work, length(work), 1))
    return nothing
end

@library function publish_row!(rows::Vector{Vector{Int64}}, work::Vector{Int64})::Nothing
    @requires length(rows) == 1
    @modifies rows
end

function read_published_row(x::Int64)
    @ensures result == 0
    rows = [Int64[0, 0]]
    work = Int64[0, 0]
    publish_row!(rows, work)
    work[1] = x
    return rows[1][1]
end
