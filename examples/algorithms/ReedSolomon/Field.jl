# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const RS_FIELD_REDUCTION = 0x1d

@spec function rs_field_xtime(a::UInt8)
    shifted = a << UInt(1)
    return a >= 0x80 ? xor(shifted, RS_FIELD_REDUCTION) : shifted
end

@spec function rs_field_mul_bits(a::UInt8, b::UInt8, bits::Int64)
    @decreases bits
    if bits <= 0
        return 0x00
    else
        rest = rs_field_mul_bits(rs_field_xtime(a), b >> UInt(1), bits - 1)
        return (b & 0x01) == 0x01 ? xor(a, rest) : rest
    end
end

@spec rs_field_mul(a::UInt8, b::UInt8) = rs_field_mul_bits(a, b, 8)

@spec function rs_field_pow(a::UInt8, n::Int64)
    @decreases n
    if n <= 0
        return 0x01
    else
        return rs_field_mul(rs_field_pow(a, n - 1), a)
    end
end

function rs_xtime(a::UInt8)
    @ensures result == rs_field_xtime(a)
    shifted = a << UInt(1)
    return a >= 0x80 ? xor(shifted, RS_FIELD_REDUCTION) : shifted
end

function rs_mul_bits(a::UInt8, b::UInt8, bits::Int64)
    @requires 0 <= bits <= 8
    @decreases bits
    @ensures result == rs_field_mul_bits(a, b, bits)
    if bits == 0
        return 0x00
    end
    rest = rs_mul_bits(rs_xtime(a), b >> UInt(1), bits - 1)
    return (b & 0x01) == 0x01 ? xor(a, rest) : rest
end

function rs_mul(a::UInt8, b::UInt8)
    @ensures result == rs_field_mul(a, b)
    return rs_mul_bits(a, b, 8)
end

function rs_pow(a::UInt8, n::Int64)
    @requires n >= 0
    @decreases n
    @ensures result == rs_field_pow(a, n)
    if n == 0
        return 0x01
    end
    half = rs_pow(a, n ÷ 2)
    square = rs_mul(half, half)
    return isodd(n) ? rs_mul(square, a) : square
end

function rs_inv(a::UInt8)
    @ensures result == rs_field_pow(a, 254)
    return rs_pow(a, 254)
end
