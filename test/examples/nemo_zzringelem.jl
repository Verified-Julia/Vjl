# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo, Test, VJL

include("../../examples/contracts/Nemo/ZZRingElem.jl")
for part in ("Machine", "Comparison", "Divrem", "Gcd", "Prime", "Sqrt")
    include("../../examples/contracts/Nemo/ZZRingElem$part.jl")
end

const BIG_SAMPLES = [big(0), big(1), big(-1), big(2), big(-2), big(3), big(7), big(-7), big(12), big(-12),
                     big(100), big(-100), big(2)^62 - 1, big(2)^62, -big(2)^62, big(2)^63 - 1, big(2)^63,
                     -big(2)^63, -big(2)^63 - 1, big(2)^64 - 1, big(2)^64, big(2)^64 + 5, -big(2)^64 - 5,
                     big(3)^80, -big(3)^80, big(2)^130 + 1]

samples(::Type{ZZRingElem}) = ZZRingElem.(BIG_SAMPLES)
samples(::Type{BigInt}) = BIG_SAMPLES
samples(::Type{Int64}) = Int64[0, 1, -1, 2, -2, 7, -7, 100, typemax(Int64), typemin(Int64), typemin(Int64) + 1]
samples(::Type{UInt64}) = UInt64[0, 1, 2, 7, 100, UInt64(2)^63, typemax(UInt64)]

model(x::Bool) = x
model(x::Integer) = big(x)
model(x::ZZRingElem) = BigInt(x)
model(x::Tuple) = map(model, x)

clause(names, exprs) = Core.eval(Main, Expr(:->, Expr(:tuple, names...),
    VJL.exact_expr(foldr((a, b) -> Expr(:&&, a, b), exprs; init = true))))

@testset "Nemo ZZRingElem library contracts" begin
    specs = VJL.read_contracts(Main, m -> m === Main).library
    @test length(specs) == 47
    for spec in specs
        spec.callee === Nemo.next_prime && continue
        names = Symbol.(spec.names)
        requires = clause(names, spec.requires)
        ensures = clause([names; :result], spec.ensures)
        admitted = 0
        for args in Iterators.product(map(samples, spec.types)...)
            exact = map(model, args)
            Base.invokelatest(requires, exact...) || continue
            admitted += 1
            result = spec.callee(map(deepcopy, args)...)
            @test result isa spec.result
            @test Base.invokelatest(ensures, exact..., model(result))
        end
        @test admitted > 0
    end
end

@testset "Nemo next prime contract" begin
    for x in -5:300
        result = BigInt(Nemo.next_prime(ZZRingElem(x)))
        @test result > x && zz_prime(result) && all(q -> !zz_prime(q), x+1:result-1)
    end
    @test !zz_prime(big(1)) && zz_prime(big(2)) && !zz_prime(big(91)) && zz_prime(big(97))
end
