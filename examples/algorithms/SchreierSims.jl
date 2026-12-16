# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec isperm_of(t::Vector{Int64}, n::Int64) =
    length(t) == n && all(x -> 1 <= x <= n, t) && all(i -> all(j -> i == j || t[i] != t[j], eachindex(t)), eachindex(t))

@spec compose(a::Vector{Int64}, b::Vector{Int64}) = [a[b[i]] for i in 1:length(b)]

@spec function reaches(gens::Vector{Vector{Int64}}, g::Vector{Int64}, target::Vector{Int64}, depth::Int64)
    @decreases depth
    return g == target || (depth > 0 ? any(s -> reaches(gens, compose(s, g), target, depth - 1), gens) : false)
end

@spec function perms(n::Int64)
    @decreases n
    return n <= 1 ? 1 : n * perms(n - 1)
end

@spec in_group(gens::Vector{Vector{Int64}}, n::Int64, g::Vector{Int64}) =
    reaches(gens, [i for i in 1:n], g, perms(n))

@spec decode(c::Int64, n::Int64) = [mod(fld(c, n^(i - 1)), n) + 1 for i in 1:n]

@spec group_size(gens::Vector{Vector{Int64}}, n::Int64) =
    count(c -> isperm_of(decode(c, n), n) && in_group(gens, n, decode(c, n)), 0:n^n-1)

const SCHREIER_TABLE_CAPACITY = 1058375744679798471

function compose_tables(left::Vector{Int64}, right::Vector{Int64})
    result = copy(right)
    n = length(right)
    i = 0
    while i < n
        i = i + 1
        result[i] = left[right[i]]
    end
    return result
end

function invert_table(table::Vector{Int64})
    result = copy(table)
    n = length(table)
    i = 0
    while i < n
        i = i + 1
        result[table[i]] = i
    end
    return result
end

function sift_insert(table::Vector{Vector{Int64}}, n::Int64, g::Vector{Int64})
    h = g
    offset = 0
    i = 0
    while i < n
        i = i + 1
        j = h[i]
        if i < j
            slot = offset + j
            t = table[slot]
            if length(t) == 0
                table[slot] = h
                return true
            end
            h = compose_tables(invert_table(t), h)
        end
        offset = offset + n
    end
    return false
end

function sims_table(generators::Vector{Vector{Int64}}, n::Int64)
    sentinel = Vector{Int64}()
    table = Vector{Vector{Int64}}()
    size = 0
    i = 0
    while i < n
        i = i + 1
        j = 0
        while j < n
            j = j + 1
            push!(table, sentinel)
            size = size + 1
        end
    end
    k = 0
    while k < length(generators)
        k = k + 1
        sift_insert(table, n, generators[k])
    end
    changed = true
    while changed
        changed = false
        a = 0
        while a < size
            a = a + 1
            left = table[a]
            if 0 < length(left)
                b = 0
                while b < size
                    b = b + 1
                    right = table[b]
                    if 0 < length(right)
                        if sift_insert(table, n, compose_tables(left, right))
                            changed = true
                        end
                    end
                end
            end
        end
    end
    return table
end

function schreier_sims(generators::Vector{Vector{Int64}}, n::Int64)
    @requires n >= 0 && n * n <= SCHREIER_TABLE_CAPACITY &&
              all(t -> isperm_of(t, n), generators)
    @ensures all(t -> isperm_of(t, n), result) &&
             all(c -> !isperm_of(decode(c, n), n) ||
                      in_group(result, n, decode(c, n)) == in_group(generators, n, decode(c, n)), 0:n^n-1)
    table = sims_table(generators, n)
    size = length(table)
    strong = Vector{Vector{Int64}}()
    c = 0
    while c < size
        c = c + 1
        if 0 < length(table[c])
            push!(strong, table[c])
        end
    end
    return strong
end

function contains(generators::Vector{Vector{Int64}}, n::Int64, g::Vector{Int64})
    @requires n >= 0 && n * n <= SCHREIER_TABLE_CAPACITY &&
              all(t -> isperm_of(t, n), generators) && isperm_of(g, n)
    @ensures result == in_group(generators, n, g)
    table = sims_table(generators, n)
    h = g
    offset = 0
    i = 0
    while i < n
        i = i + 1
        j = h[i]
        if i < j
            t = table[offset + j]
            if length(t) == 0
                return false
            end
            h = compose_tables(invert_table(t), h)
        end
        offset = offset + n
    end
    return true
end

function group_order(generators::Vector{Vector{Int64}}, n::Int64)
    @requires n >= 0 && n * n <= SCHREIER_TABLE_CAPACITY &&
              all(t -> isperm_of(t, n), generators)
    @ensures result == group_size(generators, n)
    table = sims_table(generators, n)
    order = big(1)
    offset = 0
    i = 0
    while i < n
        i = i + 1
        count = 1
        j = 0
        while j < n
            j = j + 1
            if 0 < length(table[offset + j])
                count = count + 1
            end
        end
        order = order * big(count)
        offset = offset + n
    end
    return order
end
