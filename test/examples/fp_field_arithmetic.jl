# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

include("../../examples/Nemo/FpFieldArithmetic.jl")

@testset "Nemo prime field negation and equality" begin
    @test which(-, (fpFieldElem,)).module === Nemo
    @test which(==, (fpFieldElem, fpFieldElem)).module === Nemo
    for p in (UInt(2), UInt(3), UInt(65537), UInt(9223372036854775837), UInt(18446744073709551557))
        F = Nemo.fpField(p, true)
        @test modulus(F) == p
        values = unique(UInt[0, 1, 2, p ÷ 2, p - 2, p - 1] .% p)
        for a in values
            x = fpFieldElem(a, F)
            negated = fp_neg(x)
            @test parent(negated) === F
            @test data(negated) < p
            @test data(negated) == mod(-big(a), p)
            @test data(negated) == data(-x)
            copy = deepcopy(x)
            @test data(copy) == a && parent(copy) === F
            for b in values
                y = fpFieldElem(b, F)
                @test check_parent(x, y)
                @test fp_eq(x, y) == (a == b)
                @test fp_eq(x, y) == (x == y)
                @test data(x + y) == mod(big(a) + b, p)
                @test data(x - y) == mod(big(a) - b, p)
            end
        end
    end
    first_field = Nemo.fpField(UInt(7), false)
    second_field = Nemo.fpField(UInt(7), false)
    @test first_field !== second_field
    @test_throws ErrorException check_parent(fpFieldElem(UInt(1), first_field), fpFieldElem(UInt(1), second_field))
end
