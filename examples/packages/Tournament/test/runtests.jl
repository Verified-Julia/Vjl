# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test, VJLContracts, Tournament

@testset "Tournament" begin
    @test games(4) == 6
    @test middle_seat(Int32(3), Int32(10)) == 6
    @test rank_of([9, 7, 7, 2], 7) == 2
    @test rank_of([9, 7], 1) == 0
    @test Tournament.total_games([4, 3]) == 9
end

@testset "Tournament contracts" begin
    @test VJLContracts.verify_package(Tournament)
    @test isempty(VJLContracts.check_environment(Tournament))
end
