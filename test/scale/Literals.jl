# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function window(buf::Vector{UInt8}, n::Int64, m::Int64, p::Int64, q::Int64, r::UInt64)
    @requires 0 <= n <= length(buf) < 2^56 && 0 <= m < 2^40 && 0 <= p <= 10^15 &&
              -2^62 <= q <= 2^62 && n + m < 2^57 && r <= 0xffffffff00000000
    @ensures 0 <= result < 2^57 && result == n + m
    return n + m
end

function shifted(buf::Vector{UInt8}, n::Int64, m::Int64)
    @requires 0 <= n <= length(buf) < 2^56 && 0 <= m < 2^40 && n + m < 2^57
    @ensures result == n + 2 * m && result < 2^58
    w = window(buf, n, m, 1000000000000000, -4611686018427387904, 0xffffffff00000000)
    return w + m
end

function bounded(buf::Vector{UInt8}, n::Int64, m::Int64, k::Int64)
    @requires 0 <= n <= length(buf) < 2^56 && 0 <= m < 2^40 && 0 <= k < 2^31 && n + m < 2^57
    @ensures result == n + 2 * m + k * 2^31 && result < 2^63 - 2^56
    return shifted(buf, n, m) + k * 2147483648
end
