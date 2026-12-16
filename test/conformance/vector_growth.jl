# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function grow_from_argument!(v::Vector{Int64}, x::Int64)
    push!(v, x)
    return v
end

function grow_at_width!(v::Vector{T}, more::Vector{T}) where T
    append!(v, more)
    return v
end

function grow_before_call(x::Int64)
    v = Int64[]
    push!(v, x)
    return grow_from_argument!(v, x)
end

function grow_after_call(x::Int64)
    v = Int64[]
    grow_from_argument!(v, x)
    push!(v, x)
    return v
end

function grow_after_storing(x::Int64)
    v = Int64[]
    rows = Vector{Int64}[]
    push!(rows, v)
    push!(v, x)
    return rows
end

include("../fixtures/array_growth_fixture.jl")

function grow_with_bulk(x::Int64)
    v = Int64[]
    source = Int64[x]
    for i in 1:3
        push!(v, i)
        append!(v, source)
    end
    return v
end

function append_nested_to_self(xs::Vector{Int64})
    rows = Vector{Int64}[]
    push!(rows, xs)
    append!(rows, rows)
    return rows
end

const CASES = [(grow_from_argument!, (Int64[2, 1], Int64(3))), (grow_at_width!, (UInt8[1], UInt8[2])),
               (grow_before_call, (Int64(23),)), (grow_after_call, (Int64(45),)),
               (grow_after_storing, (Int64(66),)), (grow_with_bulk, (Int64(78),)),
               (grow_after_dispatch, (true,)), (grow_after_dispatch, (false,)),
               (append_nested_to_self, (Int64[9],))]
