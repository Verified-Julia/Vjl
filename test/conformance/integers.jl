# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

add(a::Int64, b::Int64) = a + b
sub(a::Int64, b::Int64) = a - b
mul(a::Int64, b::Int64) = a * b
quo(a::Int64, b::Int64) = div(a, b)
quo2(a::Int64, b::Int64) = a ÷ b
remainder(a::Int64, b::Int64) = rem(a, b)
remainder2(a::Int64, b::Int64) = a % b
floordiv(a::Int64, b::Int64) = fld(a, b)
modulus(a::Int64, b::Int64) = mod(a, b)
smaller(a::Int64, b::Int64) = min(a, b)
larger(a::Int64, b::Int64) = max(a, b)
lt(a::Int64, b::Int64) = a < b
le(a::Int64, b::Int64) = a <= b
gt(a::Int64, b::Int64) = a > b
ge(a::Int64, b::Int64) = a >= b
eq(a::Int64, b::Int64) = a == b
ne(a::Int64, b::Int64) = a != b
same(a::Int64, b::Int64) = a === b
negate(a::Int64) = -a
magnitude(a::Int64) = abs(a)
plus(a::Int64) = +a
both(a::Int64, b::Int64) = a < 0 && b < 0
either(a::Int64, b::Int64) = a < 0 || b < 0
neither(a::Int64, b::Int64) = !(a < 0) & !(b < 0)
choose(a::Int64, b::Int64) = a < b ? a : b

add8(a::Int8, b::Int8) = a + b
mul8(a::Int8, b::Int8) = a * b
sub8(a::UInt8, b::UInt8) = a - b
quo8(a::Int8, b::Int8) = div(a, b)
lt8(a::UInt8, b::UInt8) = a < b
add32(a::Int32, b::Int32) = a + b
mulu64(a::UInt64, b::UInt64) = a * b
mixed_lt(a::Int64, b::UInt64) = a < b
mixed_eq(a::Int64, b::UInt64) = a == b
narrow(a::Int64) = Int8(a)
widen_(a::Int8) = Int64(a)
unsigned_(a::Int64) = UInt64(a)

const E64 = Int64[0, 1, -1, 2, -2, 3, 7, -7, 100, typemax(Int64), typemin(Int64),
                  typemax(Int64) - 1, typemin(Int64) + 1, 2^31, -2^31, 2^32 + 5]
const E8 = Int8[0, 1, -1, 2, 5, -5, 127, -128, 126, -127, 16]
const U8 = UInt8[0, 1, 2, 5, 16, 127, 128, 255, 254]
const U64 = UInt64[0, 1, 2, typemax(UInt64), typemax(UInt64) - 1, UInt64(2)^63, UInt64(2)^63 - 1, 2^32]

const CASES = Any[]
for f in (add, sub, mul, quo, quo2, remainder, remainder2, floordiv, modulus, smaller, larger,
          lt, le, gt, ge, eq, ne, same, both, either, neither, choose), a in E64, b in E64
    push!(CASES, (f, (a, b)))
end
for f in (negate, magnitude, plus, narrow, unsigned_), a in E64
    push!(CASES, (f, (a,)))
end
for f in (add8, mul8, quo8), a in E8, b in E8
    push!(CASES, (f, (a, b)))
end
for f in (sub8, lt8), a in U8, b in U8
    push!(CASES, (f, (a, b)))
end
for a in E8
    push!(CASES, (widen_, (a,)))
end
for a in Int32[0, 1, -1, typemax(Int32), typemin(Int32)], b in Int32[0, 1, -1, typemax(Int32), typemin(Int32)]
    push!(CASES, (add32, (a, b)))
end
for a in U64, b in U64
    push!(CASES, (mulu64, (a, b)))
end
for f in (mixed_lt, mixed_eq), a in E64, b in U64
    push!(CASES, (f, (a, b)))
end

mixed_add(a::Int64, b::Int8) = a + b
mixed_mul(a::Int8, b::Int64) = a * b
mixed_sub(a::UInt8, b::Int64) = a - b
mixed_u(a::UInt8, b::UInt64) = a + b
mixed_s(a::Int8, b::Int32) = a * b
for a in E64, b in E8
    push!(CASES, (mixed_add, (a, b)), (mixed_mul, (b, a)))
end
for a in U8, b in E64
    push!(CASES, (mixed_sub, (a, b)))
end
for a in U8, b in U64
    push!(CASES, (mixed_u, (a, b)))
end
for a in E8, b in Int32[0, 1, -1, typemax(Int32), typemin(Int32)]
    push!(CASES, (mixed_s, (a, b)))
end

fixed_values(a::T, b::T) where {T<:Integer} = (a + b, a - b, a * b, min(a, b), max(a, b), -a, abs(a))
fixed_quotient(a::T, b::T) where {T<:Integer} = div(a, b)
fixed_floor(a::T, b::T) where {T<:Integer} = fld(a, b)
fixed_remainder(a::T, b::T) where {T<:Integer} = rem(a, b)
fixed_modulus(a::T, b::T) where {T<:Integer} = mod(a, b)
for T in (Int8, UInt8, Int16, UInt16, Int32, UInt32, Int64, UInt64, Int128, UInt128)
    values = unique(T[typemin(T), typemax(T), zero(T), one(T), -one(T), T(2)])
    for a in values, b in values, fn in (fixed_values, fixed_quotient, fixed_floor, fixed_remainder, fixed_modulus)
        push!(CASES, (fn, (a, b)))
    end
end
