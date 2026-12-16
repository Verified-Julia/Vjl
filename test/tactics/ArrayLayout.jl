# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function caught_large_array(n::Int64)
    @requires n > div(typemax(Int64), 16)
    @ensures result
    try
        fill((UInt64(1), UInt64(2)), n)
        return false
    catch
        return true
    end
end

function singleton_storage(n::Int64)
    @requires 1 <= n && n <= typemax(Int64)-2
    @ensures result
    return isnothing(Vector{Nothing}(undef, n)[n])
end

function boxed_length(n::Int64)
    @requires 0 <= n <= div(typemax(Int64)-2, 8)
    @ensures result == n
    return length(fill(big(42), n))
end

function concat_rows(rows::Vector{Vector{Int64}})
    @requires length(rows) <= 1000
    @ensures result == [rows; rows]
    return [rows; rows]
end
