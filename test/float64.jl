# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Random

function render(x::Float64)
    return isnan(x) ? "nan" : string(reinterpret(UInt64, x))
end

function expected(a, b)
    x, y = reinterpret(Float64, a), reinterpret(Float64, b)
    return join((render(x + y), render(x - y), render(x * y), render(x / y),
                 x < 0 ? "domain" : render(sqrt(x)), render(-x), render(abs(x)),
                 render(Float64(reinterpret(Int64, a))), x < y, x <= y, x == y, isequal(x, y), isfinite(x)), " ")
end

function main()
    rng = Xoshiro(0x564a4c)
    edges = UInt64[0, 1, 2, 3, 0x000fffffffffffff, 0x0010000000000000, 0x0010000000000001,
                   0x3c90000000000000, 0x3ca0000000000000, 0x3fefffffffffffff, 0x3ff0000000000000,
                   0x3ff0000000000001, 0x3ff0000000000002, 0x4000000000000000, 0x4008000000000000,
                   0x7fefffffffffffff, 0x7ff0000000000000, 0x7ff0000000000001, 0x7ff8000000000000]
    append!(edges, edges .| 0x8000000000000000)
    pairs = [(a, b) for a in edges for b in edges]
    append!(pairs, [(rand(rng, UInt64), rand(rng, UInt64)) for _ in 1:4096])
    mktempdir() do work
        operands = joinpath(work, "operands")
        open(operands, "w") do io
            for (a, b) in pairs
                println(io, a, " ", b)
            end
        end
        results = readlines(`lake env lean --run $(joinpath(@__DIR__, "Float64.lean")) $operands`)
        length(results) == length(pairs) || error("expected $(length(pairs)) model results, got $(length(results))")
        for ((a, b), actual) in zip(pairs, results)
            want = expected(a, b)
            actual == want || error("binary64 operands $a $b\nJulia $want\nLean  $actual")
        end
    end
    println("matched 13 Julia binary64 outcomes for each of $(length(pairs)) bit-pattern pairs")
end

main()
