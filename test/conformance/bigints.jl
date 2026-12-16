# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

add(a::BigInt, b::BigInt) = a + b
sub(a::BigInt, b::BigInt) = a - b
mul(a::BigInt, b::BigInt) = a * b
product3(a::BigInt, b::BigInt, c::BigInt) = a * b * c
product4(a::BigInt, b::BigInt) = a * b * a * b
product5(a::BigInt, b::BigInt) = b * a * b * a * b
snoc(v::Vector{BigInt}, x::BigInt) = (w = [v; x]; w[end] = -x; w)
quo(a::BigInt, b::BigInt) = div(a, b)
remainder(a::BigInt, b::BigInt) = rem(a, b)
floordiv(a::BigInt, b::BigInt) = fld(a, b)
modulus(a::BigInt, b::BigInt) = mod(a, b)
lt(a::BigInt, b::BigInt) = a < b
le(a::BigInt, b::BigInt) = a <= b
eq(a::BigInt, b::BigInt) = a == b
ne(a::BigInt, b::BigInt) = a != b
gt(a::BigInt, b::BigInt) = a > b
negate(a::BigInt) = -a
magnitude(a::BigInt) = abs(a)
add_int(a::BigInt, b::Int64) = a + b
int_sub(a::Int64, b::BigInt) = a - b
mul_int(a::BigInt, b::Int64) = a * b
quo_int(a::BigInt, b::Int64) = div(a, b)
rem_int(a::BigInt, b::Int64) = rem(a, b)
mod_int(a::BigInt, b::Int64) = mod(a, b)
lt_int(a::BigInt, b::Int64) = a < b
int_le(a::Int64, b::BigInt) = a <= b
eq_int(a::BigInt, b::Int64) = a == b
shl(a::BigInt, n::Int64) = a << n
shr(a::BigInt, n::Int64) = a >> n
power(a::BigInt, n::Int64) = a^n
to_big(a::Int64) = big(a)
to_big2(a::Int64) = BigInt(a)
to_int(a::BigInt) = Int64(a)

const B = BigInt[0, 1, -1, 2, -2, 7, -7, 12345678901234567890, -12345678901234567890,
                 big(2)^63, big(2)^63 - 1, -big(2)^63, -big(2)^63 - 1, big(10)^40]
const I = Int64[0, 1, -1, 2, -3, 7, 64, typemax(Int64), typemin(Int64)]
const SHIFTS = Int64[0, 1, 2, 5, 63, 64, 70]

const CASES = Any[]
for f in (add, sub, mul, quo, remainder, floordiv, modulus, lt, le, eq, ne, gt), a in B, b in B
    push!(CASES, (f, (a, b)))
end
for a in B
    push!(CASES, (product3, (a, big(-3), big(7))), (product4, (a, big(-2))), (product5, (a, big(11))))
    push!(CASES, (snoc, (BigInt[], a)), (snoc, (BigInt[0, 7], a)))
end
for f in (negate, magnitude, to_int), a in B
    push!(CASES, (f, (a,)))
end
for f in (add_int, mul_int, quo_int, rem_int, mod_int, lt_int, eq_int), a in B, b in I
    push!(CASES, (f, (a, b)))
end
for f in (int_sub, int_le), a in I, b in B
    push!(CASES, (f, (a, b)))
end
for f in (shl, shr), a in B, n in SHIFTS
    push!(CASES, (f, (a, n)))
end
for a in BigInt[0, 1, -1, 2, -3, 10], n in Int64[typemin(Int64), -2, -1, 0, 1, 2, 3, 10, 40]
    push!(CASES, (power, (a, n)))
end
for f in (to_big, to_big2), a in I
    push!(CASES, (f, (a,)))
end
