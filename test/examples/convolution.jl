# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

include("../../examples/Nemo/Convolution.jl")

@testset "Nemo coefficient storage and convolution" begin
    @test Base.IteratorSize(typeof(coefficients(last(polynomial_ring(ZZ, :x))))) == Base.HasLength()
    @test_throws ArgumentError Vector{ZZRingElem}(undef, MAX_COEFFICIENTS + 1)
    for (a, b, expected) in ((Int[], [1], Int[]), ([1], Int[], Int[]), ([0], [1, 2], Int[]),
                              ([1, 0, 0], [1, 0], [1]), ([1, 2], [3, 4], [3, 10, 8]),
                              ([-1, 1], [1, 1], [-1, 0, 1]))
        @test convolution(ZZRingElem.(a), ZZRingElem.(b)) == ZZRingElem.(expected)
    end
end
