# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Test

pushfirst!(LOAD_PATH, joinpath(@__DIR__, "..", "..", "compiler"))
using VJL: @spec, @requires, @ensures, VjlReal

const SOURCE = joinpath(@__DIR__, "..", "..", "examples", "algorithms", "SpougeGamma.jl")
include(SOURCE)

function float_literals!(values, expr)
    if expr isa Float64
        push!(values, expr)
    elseif expr isa Expr
        foreach(arg -> float_literals!(values, arg), expr.args)
    end
    return values
end

function rounded_constants()
    half = BigFloat(1) / 2
    c = [sqrt(2 * BigFloat(pi))]
    for k in 1:9
        d = 10 - k
        push!(c, sqrt(BigFloat(d)) * big(d)^(k - 1) * exp(BigFloat(d)) / factorial(big(k - 1)))
    end
    return [c; exp(-half); exp(-19 * half)]
end

function half_grid_gamma(n)
    k = n ÷ 2
    iseven(n) && return BigFloat(factorial(big(k - 1)))
    return sqrt(BigFloat(pi)) * factorial(big(2k)) / (big(4)^k * factorial(big(k)))
end

function mpfr_gamma(x::BigFloat)
    y = BigFloat()
    ccall((:mpfr_gamma, Base.MPFR.libmpfr), Cint,
          (Ref{BigFloat}, Ref{BigFloat}, Base.MPFR.MPFRRoundingMode), y, x, Base.MPFR.MPFRRoundNearest)
    return y
end

@testset "Spouge coefficients and Float64 outputs" begin
    setprecision(BigFloat, 256) do
        literals = float_literals!(Set{Float64}(), Meta.parseall(read(SOURCE, String)))
        lower = setrounding(rounded_constants, BigFloat, RoundDown)
        upper = setrounding(rounded_constants, BigFloat, RoundUp)
        @test all(Float64.(lower) .== Float64.(upper))
        @test all(in(literals), Float64.(lower))
        for n in 1:32
            value = spouge_gamma_half(n)
            reference = half_grid_gamma(n)
            tolerance = (n <= 4 ? 2 : n <= 16 ? 12 : 23) / big(10)^14
            @test isfinite(value) && value > 0.0
            @test abs(BigFloat(value) - reference) <= tolerance * reference
        end
        for n in 4:31
            lower, upper = spouge_gamma_interval(n)
            for j in 0:16
                x = BigFloat(n) / 2 + BigFloat(j) / 32
                @test lower <= mpfr_gamma(x) <= upper
            end
        end
    end
end

include(joinpath(@__DIR__, "..", "..", "examples", "algorithms", "Gamma64.jl"))

@testset "Fixed-point Gamma on [1,2]" begin
    setprecision(BigFloat, 1152) do
        for mode in (RoundDown, RoundUp)
            @test setrounding(BigFloat, mode) do
                floor(Int128, log(BigFloat(2)) * big(2)^96) == GAMMA_LOG_TWO_FIXED
            end
        end
        denominator = big(2)^1074
        fractions = [(big(p), big(100)) for p in 0:100]
        append!(fractions, [(big(1), denominator), (denominator - 1, denominator)])
        for (p, q) in fractions
            value = BigFloat(gamma_unit_fixed(p, q)) / big(2)^96
            reference = mpfr_gamma(1 + BigFloat(p) / q)
            @test abs(value - reference) <= inv(BigFloat(2)^55)
        end
    end
end

@testset "Gamma64 special values and cutoff neighbors" begin
    setprecision(BigFloat, 1600) do
        values = [NaN, Inf, -Inf, 0.0, -0.0, nextfloat(0.0), prevfloat(0.0),
                  floatmin(Float64), -floatmin(Float64), floatmax(Float64), -floatmax(Float64)]
        for center in [-2.0^52, -1000.0, -513.0, -512.0, -500.0, -350.0, -184.0,
                       -173.0, -172.0, -171.0, -128.0, -2.0, -1.0, -0.5, 0.5, 1.0,
                       2.0, 32.0, 171.0, 171.624, 172.0, 173.0]
            append!(values, (prevfloat(center), center, nextfloat(center)))
        end
        for x in values
            y = gamma64(x)
            if iszero(x)
                @test isequal(y, copysign(Inf, x))
            elseif isnan(x) || x == -Inf || x < 0 && isinteger(x)
                @test isnan(y)
            elseif x == Inf
                @test y == Inf
            else
                g = mpfr_gamma(BigFloat(x))
                @test signbit(y) == signbit(g)
                if isfinite(y)
                    @test abs(y-g) <= abs(g)/BigFloat(2)^52 + inv(BigFloat(2)^1075)
                    @test abs(g) * (1-inv(BigFloat(2)^54)) < big(2)^1024-big(2)^970
                else
                    @test abs(g) * (1+inv(BigFloat(2)^54)) >= big(2)^1024-big(2)^970
                end
            end
        end
    end
end
