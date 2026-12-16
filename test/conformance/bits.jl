# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

band(a::Int64, b::Int64) = a & b
bor(a::Int64, b::Int64) = a | b
bxor(a::Int64, b::Int64) = a ⊻ b
bnot(a::Int64) = ~a
shl(a::Int64, n::Int64) = a << n
shr(a::Int64, n::Int64) = a >> n
lshr(a::Int64, n::Int64) = a >>> n
shlu(a::Int64, n::UInt64) = a << n
shru(a::Int64, n::UInt64) = a >> n
lshru(a::Int64, n::UInt64) = a >>> n
ones_(a::Int64) = count_ones(a)
zeros_(a::Int64) = count_zeros(a)
trailing(a::Int64) = trailing_zeros(a)
leading(a::Int64) = leading_zeros(a)
trailing1(a::Int64) = trailing_ones(a)
leading1(a::Int64) = leading_ones(a)
halfway(a::Int64, b::Int64) = (a + b) >>> 1
low_byte(a::Int64) = a & 0xff
is_power(a::Int64) = a > 0 && a & (a - 1) == 0
sign_(a::Int64) = sign(a)
compare(a::Int64, b::Int64) = cmp(a, b)
pick(a::Int64, b::Int64) = ifelse(a < b, a, b)
as_int(a::Int64, b::Int64) = Int64(a < b) + (a == b)
exclusive(a::Int64, b::Int64) = xor(a < 0, b < 0)
power(a::Int64, n::Int64) = a^n
ceiling(a::Int64, b::Int64) = cld(a, b)

band8(a::UInt8, b::UInt8) = a & b
bor8(a::Int8, b::Int8) = a | b
bxor8(a::UInt8, b::UInt8) = a ⊻ b
bnot8(a::UInt8) = ~a
bnoti8(a::Int8) = ~a
shl8(a::UInt8, n::Int64) = a << n
shr8(a::UInt8, n::Int64) = a >> n
shri8(a::Int8, n::Int64) = a >> n
lshri8(a::Int8, n::Int64) = a >>> n
shli8(a::Int8, n::UInt8) = a << n
ones8(a::UInt8) = count_ones(a)
trailing8(a::Int8) = trailing_zeros(a)
leading8(a::Int8) = leading_zeros(a)
leadingu8(a::UInt8) = leading_zeros(a)
bandu64(a::UInt64, b::UInt64) = a & b
bnotu64(a::UInt64) = ~a
shru64(a::UInt64, n::Int64) = a >> n
shlu64(a::UInt64, n::Int64) = a << n
leadingu64(a::UInt64) = leading_zeros(a)
band128(a::Int128, b::Int128) = a & b
shl128(a::Int128, n::Int64) = a << n
shr128(a::Int128, n::Int64) = a >> n
ones128(a::Int128) = count_ones(a)
leading128(a::Int128) = leading_zeros(a)
trailingu128(a::UInt128) = trailing_zeros(a)

const B64 = Int64[0, 1, -1, 2, -2, 3, 5, 6, 255, 256, -256, 1 << 40, -(1 << 40) + 7, typemax(Int64),
                  typemin(Int64), typemax(Int64) - 1, typemin(Int64) + 1]
const SHIFTS = Int64[0, 1, 2, 7, 8, 31, 62, 63, 64, 65, 127, 128, 1000, -1, -2, -63, -64, -65, typemax(Int64), typemin(Int64)]
const CASES = Any[]
for a in B64
    push!(CASES, (bnot, (a,)), (ones_, (a,)), (zeros_, (a,)), (trailing, (a,)), (leading, (a,)), (trailing1, (a,)),
          (leading1, (a,)), (low_byte, (a,)), (is_power, (a,)), (sign_, (a,)))
    for b in B64
        push!(CASES, (band, (a, b)), (bor, (a, b)), (bxor, (a, b)), (halfway, (a, b)), (compare, (a, b)), (pick, (a, b)),
              (as_int, (a, b)), (exclusive, (a, b)))
    end
    for n in SHIFTS
        push!(CASES, (shl, (a, n)), (shr, (a, n)), (lshr, (a, n)))
        n >= 0 && push!(CASES, (shlu, (a, UInt64(n))), (shru, (a, UInt64(n))), (lshru, (a, UInt64(n))))
    end
end
for a in Int64[0, 1, -1, 2, -2, 3, 10], n in Int64[0, 1, 2, 3, 5, 62, 63, 64]
    push!(CASES, (power, (a, n)))
end
for a in Int64[0, 1, -1, 6, -6, 7, typemax(Int64)], b in Int64[1, -1, 4, -4, 9]
    push!(CASES, (ceiling, (a, b)))
end
const U8 = UInt8[0, 1, 2, 3, 127, 128, 129, 254, 255]
const I8 = Int8[0, 1, -1, 2, -2, 64, 127, -127, -128]
for a in U8
    push!(CASES, (bnot8, (a,)), (ones8, (a,)), (leadingu8, (a,)))
    for b in U8
        push!(CASES, (band8, (a, b)), (bxor8, (a, b)))
    end
    for n in Int64[0, 1, 7, 8, 9, 64, 300, -1, -7, -8, -9]
        push!(CASES, (shl8, (a, n)), (shr8, (a, n)))
    end
end
for a in I8
    push!(CASES, (bnoti8, (a,)), (trailing8, (a,)), (leading8, (a,)))
    for b in I8
        push!(CASES, (bor8, (a, b)))
    end
    for n in Int64[0, 1, 6, 7, 8, 9, 64, -1, -7, -8]
        push!(CASES, (shri8, (a, n)), (lshri8, (a, n)))
    end
    for n in UInt8[0, 1, 7, 8, 200, 255]
        push!(CASES, (shli8, (a, n)))
    end
end
for a in UInt64[0, 1, 2, typemax(UInt64), typemax(UInt64) - 1, UInt64(1) << 63, 12345]
    push!(CASES, (bnotu64, (a,)), (leadingu64, (a,)), (bandu64, (a, UInt64(0xff00ff))))
    for n in Int64[0, 1, 63, 64, 65, -1, -64]
        push!(CASES, (shru64, (a, n)), (shlu64, (a, n)))
    end
end
for a in Int128[0, 1, -1, typemax(Int128), typemin(Int128), Int128(1) << 100, -(Int128(1) << 90) + 3]
    push!(CASES, (ones128, (a,)), (leading128, (a,)), (band128, (a, Int128(-256))), (trailingu128, (a % UInt128,)))
    for n in Int64[0, 1, 64, 126, 127, 128, 129, -1, -127, -128]
        push!(CASES, (shl128, (a, n)), (shr128, (a, n)))
    end
end
