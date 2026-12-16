# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

relations(x, y) = (x < y, x <= y, x == y, x != y, x > y, x >= y)
big_arithmetic(x, y) = (x + y, x - y, x * y, div(x, y), rem(x, y), fld(x, y), mod(x, y))

const WIDTHS = (Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128)
const CASES = Any[]

for A in (WIDTHS..., BigInt), B in (WIDTHS..., BigInt)
    x = A === BigInt ? big(2)^128 : typemax(A)
    y = B <: Signed ? -one(B) : one(B)
    push!(CASES, (relations, (x, y)), (relations, (zero(A), zero(B))))
    if A === BigInt || B === BigInt
        push!(CASES, (big_arithmetic, (x, y)), (big_arithmetic, (x, zero(B))))
    end
end

for T in (WIDTHS..., BigInt)
    name = Symbol("convert_", T)
    @eval $name(x) = (convert($T, x), $T(x))
    f = getglobal(@__MODULE__, name)
    for S in (WIDTHS..., BigInt)
        high = S === BigInt ? big(2)^128 : typemax(S)
        low = S === BigInt ? -big(2)^130 : typemin(S)
        push!(CASES, (f, (low,)), (f, (one(S),)), (f, (high,)))
    end
end
