# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test
using Random
using VJL

include(joinpath(@__DIR__, "..", "..", "examples", "algorithms", "FrequencyNormalisation.jl"))

function exhaustive_likelihood(counts, budget)
    function best(i, remaining)
        i > length(counts) && return remaining == 0 ? big(1) : big(0)
        counts[i] == 0 && return best(i + 1, remaining)
        return maximum((big(a)^counts[i] * best(i + 1, remaining - a) for a in 1:remaining);
                       init = big(0))
    end
    return best(1, budget)
end

function check_normalisation(counts, budget)
    saved = copy(counts)
    allocation = frequency_normalisation(counts, budget)
    @test counts == saved
    r = count(>(0), counts)
    if r == 0 || budget < r
        @test isempty(allocation)
    else
        @test length(allocation) == length(counts)
        @test all(i -> counts[i] > 0 ? allocation[i] >= 1 : allocation[i] == 0, eachindex(counts))
        @test sum(big, allocation) == budget
        @test prod(big(a)^c for (a, c) in zip(allocation, counts)) == exhaustive_likelihood(counts, budget)
    end
    return allocation
end

@testset "Support and global integer likelihood" begin
    for (counts, budget) in [(Int64[], 5), (zeros(Int64, 3), 5), ([0, 3, 0, 4], 1),
                             ([0, 9, 0], 11), ([0, 10, 3, 3, 0], 8)]
        check_normalisation(counts, budget)
    end
    @test check_normalisation([1, 1], 3) == [1, 2]
    @test frequency_normalisation([0, typemax(Int64), 0], typemax(Int64)) == [0, typemax(Int64), 0]
    half = div(typemax(Int64), 2)
    @test frequency_normalisation([1, 1], typemax(Int64)) == [half, half + 1]
    rng = MersenneTwister(260500579)
    for n in 1:6, budget in 1:12, repetition in 1:4
        check_normalisation(rand(rng, 0:7, n), budget)
    end
end

@testset "Table 1" begin
    @test check_normalisation([3, 2], 256) == [154, 102]
    @test check_normalisation([3046, 2582, 4294], 8) == [2, 2, 4]
    @test check_normalisation([10, 3, 3], 8) == [5, 1, 2]
    @test check_normalisation([22; fill(4, 8)], 16) == [8; fill(1, 8)]
end

@testset "Median-of-medians order statistic" begin
    rng = MersenneTwister(260500579)
    key(t) = (t[3] // t[4], t[1], t[2])
    for n in [1, 2, 4, 5, 6, 9, 10, 24, 25, 26, 99, 121]
        tickets = [(rand(rng, 1:3), rand(rng, 2:6), big(rand(rng, 1:9)), big(rand(rng, 1:9)))
                   for _ in 1:n]
        ordered = sort(tickets; by = key)
        identical = fill(first(tickets), n)
        for (input, expected) in ((tickets, ordered), (ordered, ordered), (reverse(ordered), ordered),
                                  (identical, identical)), k in 1:n
            @test key(frequency_select(input, k)) == key(expected[k])
        end
    end
end
