# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct RowCache
    entries::Matrix{Vector{Int64}}
end

@model RowCache Nothing

function inspect_rows(rows::RowCache)
    isassigned(rows.entries, 1, 1) || return 0
    v = rows.entries[1, 1]
    push!(v, 0)
    return pop!(v)
end

@library function inspect_rows(rows::RowCache)::Int64
    @ensures result == 0
end

function inspect_shared_rows!(v::Vector{Int64}, rows::RowCache)
    @requires length(v) == 4
    @modifies v
    @ensures result == 9
    a = reshape(v, 2, 2)
    inspect_rows(rows)
    v[1] = 9
    return a[1, 1]
end
