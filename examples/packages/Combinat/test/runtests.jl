# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test, VJLContracts, Combinat

@testset "Combinat" begin
    @test factorial_big(20) == factorial(big(20))
    @test triangular(10) == 55
    @test midpoint(Int32(-7), Int32(8)) == 0
    @test first_index([4, 5, 6, 5], 5) == 2
    @test count_below([3, 1, 4, 1, 5], 3) == 3
    @test Combinat.Perms.first_index([2, 3, 1], 1) == 3
end

@testset "Combinat contracts" begin
    @test VJLContracts.verify_package(Combinat)
    @test isempty(VJLContracts.check_environment(Combinat))
end
