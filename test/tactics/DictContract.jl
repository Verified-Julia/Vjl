# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function lookup_or(d::Dict{Int16,Int32}, key::Int16, fallback::Int32)
    @ensures result == get(d, key, fallback)
    return get(d, key, fallback)
end

function present_value(d::Dict{Int16,Int32}, key::Int16)
    @requires haskey(d, key)
    @ensures result == d[key]
    return d[key]
end

function store!(d::Dict{Int16,Int32}, key::Int16, value::Int32)
    @requires length(d) < 1000
    @modifies d
    @ensures haskey(d, key) && d[key] == value
    d[key] = value
    return nothing
end

function replace!(d::Dict{Int16,Int32}, key::Int16, value::Int32)
    @requires haskey(d, key)
    @modifies d
    @ensures length(d) == length(old(d)) && d[key] == value
    d[key] = value
    return nothing
end

function count!(d::Dict{Int16,Int32}, key::Int16)
    @requires haskey(d, key) && d[key] < typemax(Int32)
    @modifies d
    @ensures d[key] == old(d)[key] + 1 && length(d) == length(old(d))
    d[key] = d[key] + Int32(1)
    return nothing
end
