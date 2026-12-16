# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

const NEMO_FITS = Nemo.fits

include("../../examples/Nemo/IntegerFits.jl")

@testset "Nemo fits on Julia integers" begin
    @test which(NEMO_FITS, (Type{Int8}, Int64)).module === Nemo
    samples = Any[0, 1, -1, 127, 128, -128, -129, 255, 256, typemax(Int64), typemin(Int64),
                  typemax(UInt64), UInt64(2)^63, big(2)^63, big(2)^64, -big(2)^63 - 1, big(2)^64 - 1]
    for T in (Int8, UInt8, Int64, UInt64), a in samples
        expected = typemin(T) <= big(a) <= typemax(T)
        @test fits(T, a) == expected
        @test NEMO_FITS(T, a) == expected
    end
end
