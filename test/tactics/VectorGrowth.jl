# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include("../fixtures/array_growth_fixture.jl")

function grow_small!(a::Vector{Int64}, x::Int64)
    @modifies a
    @requires length(a) <= 1000
    @ensures a == [old(a); x]
    push!(a, x)
    return nothing
end

function grow_dispatched!(a::Vector{Int64}, take_wide::Bool, x::Int64, narrow::Int8)
    @modifies a
    @requires take_wide && length(a) <= 1000
    @ensures a == [old(a); x]
    item = take_wide ? x : narrow
    push!(a, item)
    return nothing
end

function append_to_new(a::Vector{Int64})
    @requires length(a) <= 1000
    @ensures result == a
    out = Int64[]
    append!(out, a)
    return out
end

function append_to_self(x::Int64)
    @ensures result == [x, x]
    a = Int64[x]
    append!(a, a)
    return a
end

function append_rows(xs::Vector{Int64})
    @ensures length(result) == 2 && result[1] == xs && result[2] == xs
    out = Vector{Int64}[]
    push!(out, xs)
    append!(out, out)
    return out
end
