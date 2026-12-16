# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Stack
    items::Vector{Int64}
    limit::Int64
end

struct Grid
    rows::Vector{Vector{Int64}}
    width::Int64
end

struct Shelf
    top::Stack
    labels::Tuple{Bool,Vector{Int64}}
end

function stack_size(s::Stack)
    @requires all(x -> x > 0, s.items)
    @ensures result == length(s.items) && all(x -> x > 0, s.items)
    return length(s.items)
end

function push_item!(s::Stack, x::Int64)
    @modifies s
    @requires length(s.items) < s.limit <= 1000000
    @ensures length(s.items) == length(old(s).items) + 1 && s.limit == old(s).limit
    push!(s.items, x)
    return nothing
end

function overwrite!(s::Stack, i::Int64, x::Int64)
    @modifies s
    @requires 1 <= i <= length(s.items)
    @ensures s.items[i] == x && length(s.items) == length(old(s).items)
    s.items[i] = x
    return nothing
end

function label_count(t::Tuple{Bool,Vector{Int64}})
    @ensures result == length(t[2])
    return length(t[2])
end

function pick(t::Tuple{Vector{Int64},Vector{Int64}}, i::Int64)
    @requires 1 <= i <= length(t[1])
    @ensures result == t[1][i]
    return t[1][i]
end

function shelf_size(u::Shelf)
    @requires length(u.top.items) <= u.top.limit <= 1000000 && length(u.labels[2]) <= 1000000
    @ensures result == (length(u.top.items) + length(u.labels[2]), u.labels[1])
    return (length(u.top.items) + length(u.labels[2]), u.labels[1])
end

function total(p::Stack)
    @requires length(p.items) <= 1000 && all(x -> 0 <= x <= 1000, p.items)
    @ensures 0 <= result <= 1000 * length(p.items)
    s = 0
    i = 1
    while i <= length(p.items)
        @invariant 1 <= i <= length(p.items) && 0 <= s <= 1000 * (i - 1)
        @decreases length(p.items) - i
        s += p.items[i]
        i += 1
    end
    return s
end

function row_length(g::Grid, i::Int64)
    @requires 1 <= i <= length(g.rows)
    @ensures result == length(g.rows[i])
    return length(g.rows[i])
end
