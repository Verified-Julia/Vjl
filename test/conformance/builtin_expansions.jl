# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function choose_reading(flag::Bool, x::Int64, y::Int64)
    @ensures result == (flag ? x : y)
    return ifelse(flag, x, y)
end

function flag_difference(a::Bool, b::Bool)
    @ensures result == (a == b ? 0 : 1)
    return Int64(Core.Intrinsics.xor_int(a, b))
end

first_reading(x::Int64, active::Bool) = x

function unpack_reading(pair::Tuple{Int64,Bool})
    @ensures result == pair[1]
    return first_reading(pair...)
end

function add_reading!(rows::Vector{Int64}, reading::Tuple{Int64})
    @modifies rows
    @ensures length(rows) == length(old(rows)) + 1 && rows[end] == reading[1]
    return push!(rows, reading...)
end

function check_pair(flag::Bool)
    @ensures result == flag
    pair = flag ? (true, 2) : (3, 1)
    return pair isa Tuple{Bool,Int64}
end

function assert_pair(flag::Bool)
    @ensures result == flag
    pair = flag ? (true, 2) : (3, 1)
    try
        pair::Tuple{Bool,Int64}
        return true
    catch
        return false
    end
end

reading_level::Int64 = 0

function update_level(x::Int64)
    @ensures result == x
    global reading_level = x
    return Core.getglobal(@__MODULE__, :reading_level)
end

const CASES = Any[(choose_reading, (flag, 4, 8)) for flag in (false, true)]
append!(CASES, [(flag_difference, (a, b)) for a in (false, true) for b in (false, true)])
append!(CASES, [(f, (b,)) for f in (check_pair, assert_pair) for b in (false, true)])
push!(CASES, (unpack_reading, ((7, true),)), (update_level, (12,)))
push!(CASES, (add_reading!, (Int64[2], (7,))))
