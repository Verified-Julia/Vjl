# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function fill_table(n::Int64)
    @requires 0 <= n <= 1000
    @ensures result == n
    sentinel = Int64[]
    table = Vector{Int64}[]
    i = 0
    while i < n
        i = i + 1
        push!(table, sentinel)
    end
    return length(table)
end
