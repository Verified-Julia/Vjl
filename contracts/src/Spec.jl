# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

module Spec

export bit, lsb_bits, msb_bits, slice, bits, reverse_bits, popcount

function bit(x::Integer, j::Integer)
    j < 0 && throw(DomainError(j, "bit: the index must be nonnegative"))
    return Int64((x >> j) & 1)
end

function lsb_bits(bytes::AbstractVector{UInt8}, p::Integer, n::Integer)
    n <= 63 || throw(DomainError(n, "lsb_bits: at most 63 bits fit in an Int64"))
    v = 0
    for k in max(n, 0)-1:-1:0
        q = widen(p) + k
        i = fld(q, 8) + 1
        b = 1 <= i <= length(bytes) ? bytes[i] : 0x00
        v = 2v + Int((b >> mod(q, 8)) & 0x01)
    end
    return v
end

function msb_bits(bytes::AbstractVector{UInt8}, p::Integer, n::Integer)
    n <= 63 || throw(DomainError(n, "msb_bits: at most 63 bits fit in an Int64"))
    v = 0
    for k in 0:max(n, 0)-1
        q = widen(p) + k
        i = fld(q, 8) + 1
        b = 1 <= i <= length(bytes) ? bytes[i] : 0x00
        v = 2v + Int((b >> (7 - mod(q, 8))) & 0x01)
    end
    return v
end

slice(v::AbstractVector, a::Integer, b::Integer) = v[max(a, 1):min(b, length(v))]

function bits(x::Integer, lo::Integer, n::Integer)
    lo < 0 && throw(DomainError(lo, "bits: the offset must be nonnegative"))
    0 <= n <= 63 || throw(DomainError(n, "bits: the width must lie in 0:63"))
    return Int64((big(x) >> lo) & ((big(1) << n) - 1))
end

function reverse_bits(x::Integer, n::Integer)
    0 <= n <= 63 || throw(DomainError(n, "reverse_bits: the width must lie in 0:63"))
    r = 0
    for i in 0:n-1
        r = 2r + Int((big(x) >> i) & 1)
    end
    return r
end

function popcount(x::Integer)
    x < 0 && throw(DomainError(x, "popcount: the argument must be nonnegative"))
    return Int64(count_ones(big(x)))
end

end
