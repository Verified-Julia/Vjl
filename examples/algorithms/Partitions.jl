# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const MAX_LENGTH = div(typemax(Int64) - 2, 8)

@spec occurrences(p::Vector{Int64}, x::Int64) = count(y -> y == x, p)

@spec is_partition(p::Vector{Int64}, n::Int64, k::Int64, v::Vector{Int64}, mu::Vector{Int64}) =
    length(p) == k && sum(p) == n && all(i -> p[i] >= p[i + 1], 1:k-1) &&
    all(x -> x in v, p) && all(j -> occurrences(p, v[j]) <= mu[j], 1:length(v))

@spec increasing(v::Vector{Int64}) = all(i -> v[i] < v[i + 1], 1:length(v)-1)

@spec valid_values(v::Vector{Int64}, mu::Vector{Int64}) =
    length(mu) == length(v) && increasing(v) && all(x -> x > 0, v) && all(m -> m > 0, mu)

@spec valid_sizes(n::Int64, k::Int64, v::Vector{Int64}) =
    n >= 0 && 0 <= k < MAX_LENGTH && length(v) < MAX_LENGTH

@spec valid_input(n::Int64, k::Int64, v::Vector{Int64}, mu::Vector{Int64}) =
    valid_values(v, mu) && valid_sizes(n, k, v)

@library function Base.Checked.add_with_overflow(x::Int64, y::Int64)::Tuple{Int64,Bool}
    @ensures result[2] == !(typemin(Int64) <= x + y <= typemax(Int64)) && (result[2] || result[1] == x + y)
end

@library function Base.Checked.add_with_overflow(x::Int128, y::Int128)::Tuple{Int128,Bool}
    @ensures result[2] == !(typemin(Int128) <= x + y <= typemax(Int128)) && (result[2] || result[1] == x + y)
end

@library function Base.searchsortedlast(v::Vector{Int64}, x::Int64)::Int64
    @requires all(i -> v[i] <= v[i + 1], 1:length(v)-1)
    @ensures 0 <= result <= length(v) && all(i -> v[i] <= x, 1:result) && all(i -> v[i] > x, result+1:length(v))
end

include("Partitions/Algorithm.jl")

function in_partitions(p::Vector{Int64}, n::Int64, k::Int64, v::Vector{Int64}, mu::Vector{Int64})
    @requires valid_input(n, k, v, mu) && n * length(v) <= typemax(Int64)
    @ensures result == is_partition(p, n, k, v, mu)
    return _in_partitions(p, n, k, v, mu)
end
