# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

import Hecke
import Hecke: FqField, FqFieldElem, FqPolyRing, FqPolyRingElem

@model FqField Tuple{BigInt,BigInt}
@model FqFieldElem Tuple{BigInt,BigInt,BigInt}
@model FqPolyRing Tuple{BigInt,BigInt,BigInt}
@model FqPolyRingElem Vector{BigInt}

@spec coefficients(f::Vector{BigInt}) = f[4:length(f)]

@spec canonical(c::Vector{BigInt}, p::BigInt) =
    all(k -> 0 <= c[k] < p, 1:length(c)) && (isempty(c) || c[end] != 0)

@spec prime_field_poly(f::Vector{BigInt}) =
    length(f) >= 3 && f[1] >= 2 && canonical(coefficients(f), f[1])

@spec same_ring(f::Vector{BigInt}, g::Vector{BigInt}) =
    prime_field_poly(f) && prime_field_poly(g) && f[1] == g[1] && f[2] == g[2] && f[3] == g[3]

@spec in_ring(f::Vector{BigInt}, c::Vector{BigInt}) = [f[1:3]; c]

@spec function trim(c::Vector{BigInt})
    @decreases length(c)
    return isempty(c) || c[end] != 0 ? c : trim(c[1:end-1])
end

@spec addmod(c::Vector{BigInt}, d::Vector{BigInt}, p::BigInt) =
    trim([mod((k <= length(c) ? c[k] : big(0)) + (k <= length(d) ? d[k] : big(0)), p) for k in 1:max(length(c), length(d))])

@spec submod(c::Vector{BigInt}, d::Vector{BigInt}, p::BigInt) =
    trim([mod((k <= length(c) ? c[k] : big(0)) - (k <= length(d) ? d[k] : big(0)), p) for k in 1:max(length(c), length(d))])

@spec scalemod(a::BigInt, c::Vector{BigInt}, p::BigInt) =
    trim([mod(a * c[k], p) for k in 1:length(c)])

@spec mulmod(c::Vector{BigInt}, d::Vector{BigInt}, p::BigInt) =
    isempty(c) || isempty(d) ? BigInt[] :
    trim([mod(sum(c[j] * d[k - j + 1] for j in max(1, k - length(d) + 1):min(k, length(c))), p) for k in 1:length(c)+length(d)-1])

@spec function powcoeffs(c::Vector{BigInt}, n::Int64, p::BigInt)
    @decreases n
    return n <= 0 ? trim([mod(1, p)]) : mulmod(powcoeffs(c, n - 1, p), c, p)
end

@spec inverse(a::BigInt, p::BigInt) = mod(a^(p - 2), p)

@spec division_step(c::Vector{BigInt}, g::Vector{BigInt}, p::BigInt) =
    [mod(c[k] - c[end] * inverse(g[end], p) * (k > length(c) - length(g) ? g[k - (length(c) - length(g))] : big(0)), p) for k in 1:length(c)-1]

@spec function division_tail(c::Vector{BigInt}, g::Vector{BigInt}, p::BigInt)
    @decreases length(c)
    return isempty(g) || length(c) < length(g) ? c :
        length(division_step(c, g, p)) < length(c) ? division_tail(division_step(c, g, p), g, p) : BigInt[]
end

@spec polyrem(c::Vector{BigInt}, g::Vector{BigInt}, p::BigInt) = trim(division_tail(c, g, p))

@spec function powmod(c::Vector{BigInt}, n::Int64, g::Vector{BigInt}, p::BigInt)
    @decreases n
    return n <= 0 ? polyrem([mod(1, p)], g, p) : polyrem(mulmod(powmod(c, n - 1, g, p), c, p), g, p)
end

@spec monic(c::Vector{BigInt}, p::BigInt) =
    isempty(c) ? c : [mod(c[k] * inverse(c[end], p), p) for k in 1:length(c)]

@spec function polygcd(c::Vector{BigInt}, g::Vector{BigInt}, p::BigInt)
    @decreases length(g)
    return isempty(g) ? monic(c, p) :
        length(polyrem(c, g, p)) < length(g) ? polygcd(g, polyrem(c, g, p), p) : BigInt[]
end

@library function Hecke.GF(p::Int64)::FqField
    @requires p >= 2 && all(d -> mod(p, d) != 0, 2:p-1)
    @ensures result[1] == p
end

@library function Hecke.polynomial_ring(field::FqField, s::Symbol; cached::Bool)::Tuple{FqPolyRing,FqPolyRingElem}
    @impure
    @requires field[1] >= 2 && !cached
    @ensures result[1][1] == field[1] && result[1][2] == field[2] &&
             result[2] == [field[1], field[2], result[1][3], 0, 1]
end

@library function (field::FqField)(a::Int64)::FqFieldElem
    @requires field[1] >= 2
    @ensures result == (field[1], field[2], mod(a, field[1]))
end

@library function Base.:^(f::FqPolyRingElem, n::Int64)::FqPolyRingElem
    @requires prime_field_poly(f) && n >= 0 && n * (length(f) - 3) <= typemax(Int64) - 4
    @ensures result == in_ring(f, powcoeffs(coefficients(f), n, f[1]))
end

@library function Base.:*(a::FqFieldElem, f::FqPolyRingElem)::FqPolyRingElem
    @requires prime_field_poly(f) && a[1] == f[1] && a[2] == f[2] && 0 <= a[3] < a[1]
    @ensures result == in_ring(f, scalemod(a[3], coefficients(f), f[1]))
end

@library function Base.:+(f::FqPolyRingElem, g::FqPolyRingElem)::FqPolyRingElem
    @requires same_ring(f, g)
    @ensures result == in_ring(f, addmod(coefficients(f), coefficients(g), f[1]))
end

@library function Base.:+(f::FqPolyRingElem, a::FqFieldElem)::FqPolyRingElem
    @requires prime_field_poly(f) && a[1] == f[1] && a[2] == f[2] && 0 <= a[3] < a[1]
    @ensures result == in_ring(f, addmod(coefficients(f), [a[3]], f[1]))
end

@library function Base.:-(f::FqPolyRingElem, g::FqPolyRingElem)::FqPolyRingElem
    @requires same_ring(f, g)
    @ensures result == in_ring(f, submod(coefficients(f), coefficients(g), f[1]))
end

@library function Base.powermod(f::FqPolyRingElem, n::Int64, g::FqPolyRingElem)::FqPolyRingElem
    @requires same_ring(f, g) && n >= 0 && length(g) > 3
    @ensures result == in_ring(f, powmod(coefficients(f), n, coefficients(g), f[1]))
end

@library function Base.gcd(f::FqPolyRingElem, g::FqPolyRingElem)::FqPolyRingElem
    @requires same_ring(f, g)
    @ensures result == in_ring(f, polygcd(coefficients(f), coefficients(g), f[1]))
end

@library function Hecke.degree(f::FqPolyRingElem)::Int64
    @requires prime_field_poly(f)
    @ensures result == length(f) - 4
end
