# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test, Random, VJL

module OriginalPartitions
import Base: iterate
const IntegerUnion = Integer
struct ZZRingElem <: Integer end
macro req(condition, message)
    return :($(esc(condition)) || throw(ArgumentError($(esc(message)))))
end
struct Partition{T<:IntegerUnion}
    p::Vector{T}
end
partition(p::Vector{T}; check::Bool = true) where T = Partition{T}(p)
base(P) = P.n
parts(P) = P.k
values(P) = P.v
multiplicities(P) = P.mu
include("../../examples/algorithms/Partitions/upstream/types.jl")
include("../../examples/algorithms/Partitions/upstream/partitions.jl")
Base.IteratorSize(::Type{<:PartitionsFixedNumPartsAndValues}) = Base.SizeUnknown()
Base.eltype(::Type{PartitionsFixedNumPartsAndValues{T}}) where T = Partition{T}
listed(n, k, v, mu) = [q.p for q in PartitionsFixedNumPartsAndValues(n, k, v, mu)]
end

module CheckedPartitions
using VJL
include("../../examples/algorithms/Partitions.jl")
end

contract_partition(p, n, k, v, mu) =
    isempty(p) ? k == 0 && n == 0 : CheckedPartitions.is_partition(p, n, k, v, mu)

candidates(n, k) = k == 0 ? [Int64[]] : [[p; x] for p in candidates(n, k - 1) for x in 0:n+1]

@testset "Membership agrees with the iterator and the contract" begin
    rng = MersenneTwister(6526)
    for _ in 1:400
        n = rand(rng, 0:7)
        k = rand(rng, 0:4)
        v = sort!(unique(rand(rng, 1:9, rand(rng, 0:5))))
        mu = rand(rng, 1:3, length(v))
        @test CheckedPartitions.valid_input(n, k, v, mu) && n * length(v) <= typemax(Int64)
        original = OriginalPartitions.listed(n, k, v, mu)
        @test allunique(original)
        for p in candidates(n, k)
            wanted = contract_partition(p, n, k, v, mu)
            @test CheckedPartitions.in_partitions(p, n, k, v, mu) == wanted
            @test (p in original) == wanted
        end
        @test !CheckedPartitions.in_partitions(Int64[1], n, 0, v, mu)
    end
end

@testset "Cases of the issue and the pull request" begin
    n, k, v, mu = 24, 4, [1, 5, 7, 8], [1, 3, 2, 4]
    @test OriginalPartitions.listed(n, k, v, mu) == [[8, 8, 7, 1], [7, 7, 5, 5]]
    @test CheckedPartitions.in_partitions([8, 8, 7, 1], n, k, v, mu)
    @test CheckedPartitions.in_partitions([7, 7, 5, 5], n, k, v, mu)
    @test !CheckedPartitions.in_partitions([8, 8, 8, 0], n, k, v, mu)
    @test !CheckedPartitions.in_partitions([8, 7, 8, 1], n, k, v, mu)
    @test !CheckedPartitions.is_partition([8, 8, 7, 1], n, k, v, [1, 3, 2, 1])
    @test !CheckedPartitions.in_partitions([8, 8, 7, 1], n, k, v, [1, 3, 2, 1])
    @test !CheckedPartitions.valid_input(n, k, [1, 5, 5, 8], mu)
    @test !CheckedPartitions.valid_input(n, k, v, [1, 3, 0, 4])
    @test !CheckedPartitions.valid_input(-1, k, v, mu)
end
