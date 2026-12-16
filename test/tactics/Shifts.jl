# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function signed_shifts(x::UInt64, n::Int64)
    @requires 0 <= n <= 10
    @ensures result >= 0
    return (x << 8) | (x >> 3) | (x << (n & 63))
end

function unsigned_shifts(x::UInt64, n::Int64)
    @requires 0 <= n <= 10
    @ensures result >= 0
    return (x << 0x08) | (x >> 0x03) | (x << ((n & 63) % UInt8))
end
