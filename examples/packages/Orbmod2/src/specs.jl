# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const ORBIT_PAIR_CAPACITY = big(545222025168310964)
const ORBIT_STACK_CAPACITY = big(1058375744679798471)

@spec function row_image(g::Vector{BigInt}, x::BigInt)
    matrix_rows = g[1]
    matrix_cols = g[2]
    return matrix_cols == 0 || matrix_rows == 0 ? big(0) :
        sum(big(2)^(j-1) * mod(sum(bit(x, i-1) * g[2 + (i-1)*matrix_cols + j] for i in big(1):matrix_rows), 2)
            for j in big(1):matrix_cols)
end

@spec permutes_vectors(g::Vector{BigInt}, space_size::BigInt) =
    all(x -> all(y -> row_image(g, x) != row_image(g, y), big(0):x-1),
        big(0):space_size-1)

@spec square_generator(g::Vector{BigInt}, n::BigInt) =
    g[1] == n && g[2] == n && permutes_vectors(g, big(2)^n)

@spec function reaches_vector(gens::Vector{Vector{BigInt}}, x::BigInt, y::BigInt, steps::BigInt)
    @decreases steps
    return x == y || (steps > 0 ?
        any(k -> reaches_vector(gens, row_image(gens[k], x), y, steps-1), eachindex(gens)) : false)
end

@spec orbit_minimum(gens::Vector{Vector{BigInt}}, rep::BigInt, space_size::BigInt) =
    all(x -> !reaches_vector(gens, rep, x, space_size-1), big(0):rep-1)

@spec orbit_cardinality(gens::Vector{Vector{BigInt}}, rep::BigInt, space_size::BigInt) =
    count(x -> reaches_vector(gens, rep, x, space_size-1), big(0):space_size-1)

@spec function result_storage_fits(gens::Vector{Vector{BigInt}}, space_size::BigInt, pair_limit::BigInt)
    return space_size <= pair_limit ||
           count(rep -> orbit_minimum(gens, rep, space_size), big(0):space_size-1) <= pair_limit
end

@spec function todo_storage_fits(gens::Vector{Vector{BigInt}}, space_size::BigInt, word_limit::BigInt)
    return space_size <= word_limit || (length(gens) == 1 && 1 <= word_limit) ||
           all(x -> orbit_cardinality(gens, x, space_size) <= word_limit, big(0):space_size-1)
end

@spec function orbit_dimension(gens::Vector{Vector{BigInt}}, n::BigInt)
    return max(1,n)*length(gens) < typemax(Int64) &&
           n*length(gens) <= (big(2)^60-1) && all(g -> square_generator(g, n), gens) &&
           result_storage_fits(gens, big(2)^n, ORBIT_PAIR_CAPACITY) &&
           todo_storage_fits(gens, big(2)^n, ORBIT_STACK_CAPACITY)
end

@spec orbit_input(gens::Vector{Vector{BigInt}}) =
    !isempty(gens) && all(g -> matrix_encoding(g), gens) &&
    gens[1][1] <= 63 && orbit_dimension(gens, gens[1][1])

@spec function describes_orbit(gens::Vector{Vector{BigInt}}, pair::Tuple{UInt64,UInt64}, space_size::BigInt)
    rep = big(pair[2])
    return rep < space_size && orbit_minimum(gens, rep, space_size) &&
           pair[1] == orbit_cardinality(gens, rep, space_size)
end

@spec reported_orbits(gens::Vector{Vector{BigInt}}, pairs::Vector{Tuple{UInt64,UInt64}}, space_size::BigInt) =
    all(pair -> describes_orbit(gens, pair, space_size), pairs)

@spec increasing_representatives(pairs::Vector{Tuple{UInt64,UInt64}}) =
    all(k -> pairs[k-1][2] < pairs[k][2], 2:length(pairs))

@spec has_representative(gens::Vector{Vector{BigInt}}, pairs::Vector{Tuple{UInt64,UInt64}},
                         x::BigInt, space_size::BigInt) =
    any(pair -> reaches_vector(gens, big(pair[2]), x, space_size-1), pairs)

@spec covers_vectors(gens::Vector{Vector{BigInt}}, pairs::Vector{Tuple{UInt64,UInt64}}, space_size::BigInt) =
    all(x -> has_representative(gens, pairs, x, space_size), big(0):space_size-1)

@spec function orbit_partition(gens::Vector{Vector{BigInt}}, pairs::Vector{Tuple{UInt64,UInt64}})
    space_size = big(2)^gens[1][1]
    return reported_orbits(gens, pairs, space_size) && increasing_representatives(pairs) &&
           covers_vectors(gens, pairs, space_size)
end
