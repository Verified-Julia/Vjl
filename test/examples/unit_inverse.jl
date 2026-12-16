# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

include("../../examples/Nemo/UnitInverse.jl")

@testset "Nemo inverse of an integer unit" begin
    @test which(inv, (ZZRingElem,)).module === Nemo
    for x in (1, -1)
        @test unit_inverse(ZZRingElem(x)) * x == 1
        @test unit_inverse(ZZRingElem(x)) == inv(ZZRingElem(x))
    end
    @test_throws DivideError unit_inverse(ZZRingElem(0))
    @test_throws DivideError inv(ZZRingElem(0))
    for x in (2, -2, big(2)^70)
        @test_throws ArgumentError unit_inverse(ZZRingElem(x))
        @test_throws ArgumentError inv(ZZRingElem(x))
    end
    for a in (big(-3), big(0), big(5), big(2)^70), b in (big(-3), big(0), big(5), big(2)^70)
        @test sign(cmp(ZZRingElem(a), ZZRingElem(b))) == cmp(a, b)
    end
end
