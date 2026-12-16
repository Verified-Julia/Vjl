# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function countdown(n::Int64, acc::Int64)
    @requires 0 <= n <= 1000 && 0 <= acc <= 1000
    @ensures result == old(acc) + old(n)
    while n > 0
        n -= 1
        acc += 1
    end
    return acc
end

function pick(flag::Bool, a::Int64, b::Int64)
    return flag ? a : b
end

function usepick(kind::Int64, a::Int64, b::Int64)
    @ensures result == (kind == 2 ? a : b)
    return pick(kind == 2, a, b)
end

function fill1!(x::Vector{Int64})
    x[1] = 1
    return nothing
end

function twice(v::Vector{Int64}, w::Vector{Int64})
    fill1!(v)
    fill1!(w)
    return v[1] + w[1]
end

function usetwice(n::Int64)
    @requires 1 <= n <= 10
    @ensures result == 2
    v = zeros(Int64, n)
    w = zeros(Int64, n)
    return twice(v, w)
end

function bump!(v::Vector{Int64}, n::Int64)
    @modifies v
    @requires 0 <= n <= length(v) && length(v) <= 1000
    @ensures length(v) == length(old(v))
    lim = length(v)
    i = 1
    while i <= n
        if i <= lim
            v[i] = 0
        end
        i += 1
    end
    return nothing
end

function status(x::Int64)
    x < 0 && return -1
    return 0
end

function vague_status(x::Int64)
    x < 0 && return -1
    return 0
end

function usestatus(x::Int64)
    @ensures result >= -1 && result <= 0
    vague_status(x)
    return status(x)
end

function swap2(a::Int64, b::Int64)
    return (b, a)
end

function useswap(a::Int64, b::Int64)
    @requires -1000 <= a <= 1000 && -1000 <= b <= 1000
    @ensures result == a - b
    x, y = swap2(a, b)
    return y - x
end
