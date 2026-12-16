# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

const NEMO_CMPABS = Nemo.cmpabs

include("../../examples/Nemo/Cmpabs.jl")

@testset "Nemo cmpabs on machine integers" begin
    @test which(NEMO_CMPABS, (Int, Int)).module === Nemo
    values = Int[0, 1, -1, 2, -2, 7, -7, 100, -100, typemax(Int), typemin(Int) + 1, typemax(Int) - 1]
    for a in values, b in values
        expected = cmp(abs(big(a)), abs(big(b)))
        @test cmpabs(a, b) == expected
        @test NEMO_CMPABS(a, b) == expected
    end
    @test NEMO_CMPABS(typemin(Int), 0) == -1
    @test NEMO_CMPABS(typemin(Int), typemax(Int)) == -1
    @test NEMO_CMPABS(0, typemin(Int)) == 1
end
