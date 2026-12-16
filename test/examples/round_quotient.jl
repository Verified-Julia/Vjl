# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

include("../../examples/Nemo/RoundQuotient.jl")

@testset "Nemo rounded integer quotient" begin
    @test which(round, (Type{ZZRingElem}, ZZRingElem, ZZRingElem)).module === Nemo
    values = [big(0), big(1), big(-1), big(2), big(-2), big(3), big(-3), big(5), big(-5), big(7), big(-7),
              big(10), big(-10), big(2)^63 - 1, -big(2)^63, big(2)^64 + 1, -big(2)^64 - 1, big(3)^70]
    for a in values, b in values
        iszero(b) && continue
        r = BigInt(round_quotient(ZZRingElem, ZZRingElem(a), ZZRingElem(b)))
        @test r == BigInt(round(ZZRingElem, ZZRingElem(a), ZZRingElem(b)))
        @test r == round(BigInt, a // b, RoundNearestTiesAway)
        @test 2 * abs(r * b - a) <= abs(b)
        @test 2 * abs(r * b - a) < abs(b) || abs(r * b) > abs(a)
    end
    @test round_quotient(ZZRingElem, ZZRingElem(1), ZZRingElem(2)) == 1
    @test round_quotient(ZZRingElem, ZZRingElem(-1), ZZRingElem(2)) == -1
    @test round_quotient(ZZRingElem, ZZRingElem(5), ZZRingElem(-2)) == -3
    @test_throws DivideError round_quotient(ZZRingElem, ZZRingElem(1), ZZRingElem(0))
end
