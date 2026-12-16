# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

include("../../examples/Nemo/ExactQuotient.jl")

@testset "Nemo exact integer division" begin
    @test which(divexact, (ZZRingElem, ZZRingElem)).module === Nemo
    values = [big(1), big(-1), big(2), big(-3), big(7), big(2)^64 + 1, -big(3)^70]
    for q in [big(0); values], y in values
        x = q * y
        @test exact_quotient(ZZRingElem(x), ZZRingElem(y)) == q
        @test divexact(ZZRingElem(x), ZZRingElem(y)) == q
        @test fdivrem(ZZRingElem(x), ZZRingElem(y)) == (q, 0)
    end
    for (x, y) in ((7, 2), (-7, 2), (7, -2), (-7, -2), (1, 3))
        @test_throws ArgumentError exact_quotient(ZZRingElem(x), ZZRingElem(y))
        @test_throws ArgumentError divexact(ZZRingElem(x), ZZRingElem(y))
        @test tdivrem(ZZRingElem(x), ZZRingElem(y)) == (div(x, y), rem(x, y))
        @test fdivrem(ZZRingElem(x), ZZRingElem(y)) == (fld(x, y), mod(x, y))
    end
    @test_throws DivideError exact_quotient(ZZRingElem(1), ZZRingElem(0))
    @test_throws DivideError divexact(ZZRingElem(1), ZZRingElem(0))
end
