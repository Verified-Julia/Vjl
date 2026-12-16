# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

include("../../examples/Nemo/ScalarMatrix.jl")

encoded(m::ZZMatrix) = BigInt[nrows(m); ncols(m); [BigInt(m[i, j]) for i in 1:nrows(m) for j in 1:ncols(m)]]

@testset "Nemo comparison of an integer matrix with a scalar" begin
    @test which(==, (ZZMatrix, Int)).module === Nemo
    cases = Tuple{Int,Int,Vector{Int}}[]
    for r in 0:3, c in 0:3, y in (0, 1, -2)
        diagonal = [i == j ? y : 0 for i in 1:r for j in 1:c]
        push!(cases, (r, c, diagonal))
        for k in 1:r*c, change in (1, -3)
            entries = copy(diagonal)
            entries[k] += change
            push!(cases, (r, c, entries))
        end
    end
    for (r, c, entries) in cases, y in (0, 1, -2)
        m = matrix(ZZ, r, c, entries)
        model = encoded(m)
        @test matrix_encoding(model)
        expected = all(m[i, j] == (i == j ? y : 0) for i in 1:r, j in 1:c)
        @test scalar_matrix(m, y) == expected
        @test (m == y) == expected
        @test (diagonal_prefix(model, big(y), big(min(r, c))) && rows_prefix(model, big(r))) == expected
        for i in 1:r, j in 1:c
            @test m[i, j] == model[2 + (i - 1) * c + j]
        end
    end
    huge = matrix(ZZ, 2, 2, [big(2)^70, 0, 0, big(2)^70])
    @test !scalar_matrix(huge, typemax(Int))
    @test scalar_matrix(matrix(ZZ, 2, 3, [5, 0, 0, 0, 5, 0]), 5)
    @test scalar_matrix(zero_matrix(ZZ, 0, 3), 7)
end
