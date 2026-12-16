# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function rs_poly_degree(p::Vector{UInt8})
    k = length(p)
    while k > 0
        if p[k] != 0x00
            return k - 1
        end
        k -= 1
    end
    return -1
end

function rs_poly_monomial(k::Int64, a::UInt8)
    if a == 0x00
        return UInt8[]
    end
    p = zeros(UInt8, k + 1)
    p[k + 1] = a
    return p
end

function rs_poly_axpy(p::Vector{UInt8}, q::Vector{UInt8}, scale::UInt8, shift::Int64)
    n = max(length(p), shift + length(q))
    out = zeros(UInt8, n)
    i = 1
    while i <= n
        a = i <= length(p) ? p[i] : 0x00
        b = shift < i <= shift + length(q) ? q[i - shift] : 0x00
        out[i] = xor(a, rs_mul(scale, b))
        i += 1
    end
    return out[1:rs_poly_degree(out)+1]
end

function rs_poly_coeff_product(p::Vector{UInt8}, q::Vector{UInt8}, k::Int64)
    i = max(0, k + 1 - length(q))
    last = min(k, length(p) - 1)
    a = 0x00
    while i <= last
        a = xor(a, rs_mul(p[i + 1], q[k - i + 1]))
        i += 1
    end
    return a
end
