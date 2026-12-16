# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function fnv_step(h::UInt64, b::UInt64)
    @ensures result == mod(xor(h, b) * 0x00000100000001b3, 2^64)
    return xor(h, b) * 0x00000100000001b3
end

function checked_step(h::Int64)
    @requires 0 <= h && h <= 2^32
    @ensures result == h * 3
    return h * 3
end

function unsigned_step(h::UInt64)
    @ensures result == mod(h * 3, 2^64)
    return h * 0x0000000000000003
end
