# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function dictionary_update(key::Int16, other::Int16, value::Int32, replacement::Int32)
    @ensures result[1] == replacement
    @ensures result[2] == value
    @ensures result[3] == (key == other ? replacement : value)
    @ensures result[4] == replacement
    @ensures result[5] == (key == other ? 1 : 2)
    @ensures result[6] && result[7]
    d = Dict{Int16,Int32}()
    initial = get(d, key, replacement)
    alias = d
    alias[key] = value
    first = d[key]
    d[other] = value
    same = setindex!(alias, replacement, other) === d
    return (initial, first, d[key], d[other], length(d), haskey(d, other), same)
end

function dictionary_missing(key::UInt8, fallback::Int64)
    @ensures result == fallback
    d = Dict{UInt8,Int64}()
    try
        return d[key]
    catch
        return fallback
    end
end

function dictionary_replace!(d::Dict{Int16,Int32}, key::Int16, replacement::Int32)
    @modifies d
    @ensures result == replacement
    if haskey(d, key)
        d[key] = replacement
        return d[key]
    end
    return get(d, key, replacement)
end

function dictionary_overwrite!(d::Dict{Int16,Int32}, key::Int16, value::Int32)
    @requires haskey(d, key)
    @modifies d
    @ensures d[key] == value && length(d) == length(old(d))
    @ensures get(d, key, value) == value
    d[key] = value
    return nothing
end
