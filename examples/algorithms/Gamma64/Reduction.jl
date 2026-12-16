# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function gamma_product(start::BigInt, step::BigInt, n::Int64)
    j = 0
    product = big(1)
    while j < n
        product *= start + step*j
        j += 1
    end
    return product
end

function gamma_reduced_ratio(k::Int64, p::BigInt, q::BigInt)
    @requires -512 <= k <= 171 && 0 <= p < q && (k > 0 || p > 0)
    @ensures result[2] > 0
    @ensures abs(VjlReal(result[1]) / result[2] - gamma(VjlReal(k) + VjlReal(p) / q)) <= abs(gamma(VjlReal(k) + VjlReal(p) / q)) / 2^54
    a = gamma_unit_fixed(p, q)
    scale = big(2)^96
    if k > 0
        n = k - 1
        product = gamma_product(q+p, q, n)
        return (a*product, scale*q^n)
    end
    n = -k
    product = gamma_product(q-p, q, n)
    return ((big(-1)^n * a)*q^(n+1), (scale*p)*product)
end
