# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function query_size(v::Vector{Int64})
    @ensures result == length(v)
    return size(v)[1]
end

function query_indices(v::Vector{Int64})
    @ensures result == length(v)
    return length(eachindex(v))
end

function query_first(v::Vector{Int64})
    @requires length(v) >= 1
    @ensures result == v[1]
    return first(v)
end

function query_last(v::Vector{Int64})
    @requires length(v) >= 1
    @ensures result == v[length(v)]
    return last(v)
end

function query_nested_first(vs::Vector{Vector{Int64}})
    @requires length(vs) >= 1
    @ensures result == length(vs[1])
    return length(first(vs))
end

function query_nested_last(vs::Vector{Vector{Int64}})
    @requires length(vs) >= 1
    @ensures result == length(vs[length(vs)])
    return length(last(vs))
end

function query_sum(v::Vector{Int64})
    @requires typemin(Int64) <= sum(v) <= typemax(Int64)
    @ensures result == sum(v)
    return sum(v)
end

function query_unsigned_sum(v::Vector{UInt64})
    @requires sum(v) <= typemax(UInt64)
    @ensures result == sum(v)
    return sum(v)
end

function query_big_sum(v::Vector{BigInt})
    @ensures result == sum(v)
    return sum(v)
end

function query_maximum(v::Vector{Int64})
    @requires length(v) >= 1
    @ensures result in v && all(v[i] <= result for i in 1:length(v))
    return maximum(v)
end

function query_minimum(v::Vector{Int8})
    @requires length(v) >= 1
    @ensures result in v && all(result <= v[i] for i in 1:length(v))
    return minimum(v)
end

function query_in(x::Int64, v::Vector{Int64})
    @ensures result == (x in v)
    return x in v
end

function query_equal(a::Vector{Int64}, b::Vector{Int64})
    @ensures result == (a == b)
    return a == b
end

function query_reverse(v::Vector{Int64})
    @requires length(v) >= 1
    @ensures length(result) == length(v) && result[1] == v[length(v)]
    return reverse(v)
end

function query_reverse!(v::Vector{Int64})
    @modifies v
    @ensures length(v) == length(old(v)) && all(v[i] == old(v)[length(v) + 1 - i] for i in 1:length(v))
    reverse!(v)
    return nothing
end

function query_clear(v::Vector{Int64})
    @modifies v
    @ensures result == 0 && isempty(v)
    empty!(v)
    return length(v)
end

function query_nested_reverse(k::Int64)
    @requires 0 <= k <= 10
    @ensures result == k
    vs = Vector{Int64}[]
    push!(vs, Int64[1])
    push!(vs, fill(k, k))
    reverse!(vs)
    w = reverse(vs)
    return length(vs[1]) + length(w[1]) - 1
end

function query_nested_clear(k::Int64)
    @ensures result == 0
    vs = Vector{Int64}[]
    push!(vs, Int64[k])
    empty!(vs)
    return length(vs)
end

function query_bool_equal(x::Bool, y::Bool)
    @ensures result == (x == y)
    return x == y
end

function query_range_length(n::Int64)
    @requires 0 <= n
    @ensures result == n
    return length(1:n)
end

function query_shift(x::BigInt, n::Int64)
    @requires 0 <= n
    @ensures result == x * 2^n
    return x << n
end

function query_unshift(x::BigInt, n::Int64)
    @requires 0 <= n && 0 <= x
    @ensures 0 <= result <= x
    return x >> n
end

function query_string_length(s::String)
    @requires length(s) <= 1000
    @ensures result == length(s)
    return length(s)
end

function query_string_concat(s::String)
    @ensures result
    return s * "" == s
end
