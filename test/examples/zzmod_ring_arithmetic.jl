# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

include("../../examples/Nemo/ZZModRingArithmetic.jl")

@testset "Nemo residue ring arithmetic" begin
    for f in (+, -, ==)
        @test which(f, (ZZModRingElem, ZZModRingElem)).module === Nemo
    end
    @test which(-, (ZZModRingElem,)).module === Nemo
    for n in (big(1), big(2), big(7), big(2)^64 - 59, big(2)^64 + 13, big(3)^80)
        R = ZZModRing(ZZRingElem(n), true)
        @test modulus(R) == n
        values = unique(mod.([big(0), big(1), big(2), n ÷ 2, n - 2, n - 1], n))
        for a in values
            x = ZZModRingElem(ZZRingElem(a), R)
            negated = zzmod_neg(x)
            @test parent(negated) === R
            @test data(negated) == mod(-a, n)
            @test data(negated) == data(-x)
            copy = deepcopy(x)
            @test data(copy) == a && parent(copy) === R
            for b in values
                y = ZZModRingElem(ZZRingElem(b), R)
                @test check_parent(x, y)
                sum = zzmod_add(x, y)
                difference = zzmod_sub(x, y)
                @test parent(sum) === R && parent(difference) === R
                @test data(sum) == mod(a + b, n)
                @test data(difference) == mod(a - b, n)
                @test data(sum) == data(x + y)
                @test data(difference) == data(x - y)
                @test zzmod_eq(x, y) == (a == b)
                @test zzmod_eq(x, y) == (x == y)
            end
            @test data(x) == a
        end
    end
    first_ring = ZZModRing(ZZRingElem(7), false)
    second_ring = ZZModRing(ZZRingElem(7), false)
    other_ring = ZZModRing(ZZRingElem(5), false)
    @test first_ring !== second_ring
    x = ZZModRingElem(ZZRingElem(5), first_ring)
    y = ZZModRingElem(ZZRingElem(4), second_ring)
    @test check_parent(x, y)
    @test parent(zzmod_add(x, y)) === first_ring && data(zzmod_add(x, y)) == 2
    @test parent(zzmod_sub(y, x)) === second_ring && data(zzmod_sub(y, x)) == 6
    @test parent(x + y) === first_ring && data(x + y) == 2
    @test !zzmod_eq(x, y)
    @test_throws ErrorException check_parent(x, ZZModRingElem(ZZRingElem(1), other_ring))
end
