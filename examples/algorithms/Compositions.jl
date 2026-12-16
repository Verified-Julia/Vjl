# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec is_composition(c::Vector{Int64}, n::Int64) = all(x -> x > 0, c) && sum(c) == n

@spec all_distinct(cs::Vector{Vector{Int64}}) =
    all(i -> all(j -> i == j || cs[i] != cs[j], 1:length(cs)), 1:length(cs))

function composition_of(mask::Int64, n::Int64)
    c = Int64[]
    part = 1
    m = mask
    b = 1
    while b < n
        if mod(m, 2) == 1
            push!(c, part)
            part = 1
        else
            part += 1
        end
        m = fld(m, 2)
        b += 1
    end
    push!(c, part)
    return c
end

function compositions(n::Int64)
    @requires 1 <= n <= 60
    @ensures length(result) == 2^(n - 1) && all(c -> is_composition(c, n), result) && all_distinct(result)
    total = 1
    k = 1
    while k < n
        total *= 2
        k += 1
    end
    result = Vector{Int64}[]
    mask = 0
    while mask < total
        push!(result, composition_of(mask, n))
        mask += 1
    end
    return result
end
