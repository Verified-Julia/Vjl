# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function low_bit(x::Int64)
    @ensures result == (isodd(x) ? 1 : 0)
    return x & 1
end

function cancel_mask(x::UInt64, mask::UInt64)
    @ensures result == x
    return xor(xor(x, mask), mask)
end

function population(x::UInt64)
    @ensures 0 <= result <= 64
    return count_ones(x)
end

function sign_fill(x::Int32)
    @ensures result == (x < 0 ? -1 : 0)
    return x >> UInt(32)
end

function shift_byte(x::UInt8, n::Int64)
    @requires 0 <= n <= 7
    @ensures result == x << n
    return x << n
end
