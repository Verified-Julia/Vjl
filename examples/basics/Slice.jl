# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function slice_length_or(v::Vector{Int64}, first::Int64, last::Int64)
    @ensures result == -1 || result == (last < first ? 0 : (1 <= first && last <= length(v) ? last - first + 1 : -1))
    try
        return length(v[first:last])
    catch
        return -1
    end
end

function slice_rows(rows::Vector{Vector{Int64}}, first::Int64, last::Int64)
    @requires 1 <= first <= last <= length(rows)
    @ensures result == rows[first:last]
    return rows[first:last]
end
