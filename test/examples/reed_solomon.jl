# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test, Random, VJL

module CheckedRS
using VJL
include("../../examples/algorithms/ReedSolomon.jl")
end

function reference_mul(a::UInt8, b::UInt8)
    product = UInt16(0)
    for j in 0:7
        isodd(b >> j) && (product ⊻= UInt16(a) << j)
    end
    for j in 14:-1:8
        isodd(product >> j) && (product ⊻= UInt16(0x11d) << (j - 8))
    end
    return UInt8(product)
end

function reference_product(p, q)
    r = zeros(UInt8, length(p) + length(q) - 1)
    for i in eachindex(p), j in eachindex(q)
        r[i + j - 1] ⊻= reference_mul(p[i], q[j])
    end
    return r
end

function reference_encode(message, n)
    generator = UInt8[1]
    root = 0x01
    for _ in 1:n-length(message)
        root = reference_mul(root, 0x02)
        generator = reference_product(generator, UInt8[root, 1])
    end
    return reference_product(message, generator)
end

const REPAIRS = (CheckedRS.rs_pgz, CheckedRS.rs_berlekamp_massey,
                 CheckedRS.rs_sugiyama, CheckedRS.rs_forney)

@testset "PGZ pivoting and singular systems" begin
    expected = UInt8[0x87, 0x39, 0xfe]
    coefficients = UInt8[0 0 2; 3 0 1; 0 4 5]
    augmented = UInt8[]
    for row in eachrow(coefficients)
        append!(augmented, row)
        push!(augmented, reduce(xor, reference_mul.(row, expected)))
    end
    original = copy(augmented)
    reduced = CheckedRS.rs_reduce_system(augmented, 3)
    @test reshape(reduced, 4, 3)' == hcat(UInt8[1 0 0; 0 1 0; 0 0 1], expected)
    @test augmented == original
    @test isempty(CheckedRS.rs_reduce_system(UInt8[1, 0, 7, 1, 0, 9], 2))
end

@testset "Locator normalization with a zero initial discrepancy" begin
    expected = reference_product(UInt8[1, 1], UInt8[1, 2])
    syndromes = UInt8[0, 6, 10, 18]
    @test CheckedRS.rs_syndromes(UInt8[2, 1, 0, 0, 0, 0], 1) == syndromes
    for locator in (CheckedRS.rs_bm_locator, CheckedRS.rs_sugiyama_locator)
        @test locator(UInt8[]) == UInt8[1]
        @test locator(zeros(UInt8, 4)) == UInt8[1]
        @test locator(syndromes) == expected
    end
    @test isempty(CheckedRS.rs_sugiyama_locator(UInt8[0, 1]))
end

@testset "Binary field and correction contract" begin
    @test all(CheckedRS.rs_mul(a,b) == reference_mul(a,b) for a in 0x00:0xff, b in 0x00:0xff)
    @test CheckedRS.rs_corrects(UInt8[42], 1, UInt8[42])
    @test !CheckedRS.rs_corrects(UInt8[42], 1, UInt8[43])
    word = reference_encode(UInt8[0x5e], 3)
    @test CheckedRS.rs_codeword(word, 1)
    for i in eachindex(word), value in 0x01:0xff
        received = copy(word)
        received[i] ⊻= value
        @test !CheckedRS.rs_restores(word, received, received, 1)
        for repair in REPAIRS
            @test repair(received, 1) == word
        end
    end
end

@testset "Shortened RS words through the correction radius" begin
    rng = MersenneTwister(0x11d)
    for (n,k) in [(1,1), (2,1), (7,3), (15,9), (17,10), (31,25), (255,223), (255,1)]
        for message in (zeros(UInt8,k), rand(rng, UInt8, k))
            word = reference_encode(message, n)
            @test CheckedRS.rs_codeword(word, k)
            t = (n - k) ÷ 2
            for e in unique([0, min(1,t), t])
                received = copy(word)
                for i in randperm(rng,n)[1:e]
                    received[i] ⊻= rand(rng, 0x01:0xff)
                end
                @test CheckedRS.rs_distance(word, received) == e
                for repair in REPAIRS
                    input = copy(received)
                    @test repair(input,k) == word
                    @test input == received
                end
            end
        end
    end
end
