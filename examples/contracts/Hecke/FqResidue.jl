# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

import Hecke.AbstractAlgebra.Generic: EuclideanRingResidueRing, EuclideanRingResidueRingElem, EuclideanRingResidueMap

@model EuclideanRingResidueRing{FqPolyRingElem} Vector{BigInt}
@model EuclideanRingResidueMap{FqPolyRing,EuclideanRingResidueRing{FqPolyRingElem}} Vector{BigInt}
@model EuclideanRingResidueRingElem{FqPolyRingElem} Vector{BigInt}

@spec prime_characteristic(p::BigInt) = p >= 2 && all(d -> mod(p, d) != 0, 2:p-1)

@spec residue_modulus(h::Vector{BigInt}) =
    prime_field_poly(h) && 5 <= length(h) <= div(typemax(Int64), 2) && h[end] == 1

@spec modulus(a::Vector{BigInt}) = [a[1:3]; a[5:a[4]+4]]

@spec representative(a::Vector{BigInt}) = [a[1:3]; a[a[4]+5:length(a)]]

@spec residue(a::Vector{BigInt}) =
    length(a) >= 4 && 2 <= a[4] <= length(a) - 4 && residue_modulus(modulus(a)) &&
    prime_field_poly(representative(a)) && length(representative(a)) < length(modulus(a))

@spec same_residue_ring(a::Vector{BigInt}, b::Vector{BigInt}) =
    residue(a) && residue(b) && modulus(a) == modulus(b)

@spec reduce(h::Vector{BigInt}, c::Vector{BigInt}) =
    [h[1:3]; big(length(h) - 3); coefficients(h); polyrem(c, coefficients(h), h[1])]

@library function Hecke.residue_ring(ring::FqPolyRing, h::FqPolyRingElem)::Tuple{EuclideanRingResidueRing{FqPolyRingElem},EuclideanRingResidueMap{FqPolyRing,EuclideanRingResidueRing{FqPolyRingElem}}}
    @requires prime_field_poly(h) && 5 <= length(h) <= div(typemax(Int64), 2) && ring == (h[1], h[2], h[3])
    @ensures result[1] == in_ring(h, monic(coefficients(h), h[1])) && result[2] == result[1]
end

@library function (quotient::EuclideanRingResidueRing{FqPolyRingElem})(f::FqPolyRingElem)::EuclideanRingResidueRingElem{FqPolyRingElem}
    @requires residue_modulus(quotient) && same_ring(quotient, f)
    @ensures result == reduce(quotient, coefficients(f))
end

@library function Hecke.lift(a::EuclideanRingResidueRingElem{FqPolyRingElem})::FqPolyRingElem
    @requires residue(a)
    @ensures result == representative(a)
end

@library function Base.:(==)(a::EuclideanRingResidueRingElem{FqPolyRingElem}, b::EuclideanRingResidueRingElem{FqPolyRingElem})::Bool
    @requires same_residue_ring(a, b)
    @ensures result == (a == b)
end

@library function Base.:-(a::EuclideanRingResidueRingElem{FqPolyRingElem})::EuclideanRingResidueRingElem{FqPolyRingElem}
    @requires residue(a)
    @ensures result == reduce(modulus(a), submod(BigInt[], coefficients(representative(a)), a[1]))
end

@library function Base.:+(a::EuclideanRingResidueRingElem{FqPolyRingElem}, b::EuclideanRingResidueRingElem{FqPolyRingElem})::EuclideanRingResidueRingElem{FqPolyRingElem}
    @requires same_residue_ring(a, b)
    @ensures result == reduce(modulus(a), addmod(coefficients(representative(a)), coefficients(representative(b)), a[1]))
end

@library function Base.:-(a::EuclideanRingResidueRingElem{FqPolyRingElem}, b::EuclideanRingResidueRingElem{FqPolyRingElem})::EuclideanRingResidueRingElem{FqPolyRingElem}
    @requires same_residue_ring(a, b)
    @ensures result == reduce(modulus(a), submod(coefficients(representative(a)), coefficients(representative(b)), a[1]))
end

@library function Base.:*(a::EuclideanRingResidueRingElem{FqPolyRingElem}, b::EuclideanRingResidueRingElem{FqPolyRingElem})::EuclideanRingResidueRingElem{FqPolyRingElem}
    @requires same_residue_ring(a, b)
    @ensures result == reduce(modulus(a), mulmod(coefficients(representative(a)), coefficients(representative(b)), a[1]))
end

@library function Base.:*(n::Int64, a::EuclideanRingResidueRingElem{FqPolyRingElem})::EuclideanRingResidueRingElem{FqPolyRingElem}
    @requires residue(a)
    @ensures result == reduce(modulus(a), scalemod(mod(n, a[1]), coefficients(representative(a)), a[1]))
end

@library function Base.:^(a::EuclideanRingResidueRingElem{FqPolyRingElem}, n::Int64)::EuclideanRingResidueRingElem{FqPolyRingElem}
    @requires residue(a) && n >= 0
    @ensures result == reduce(modulus(a), powmod(coefficients(representative(a)), n, coefficients(modulus(a)), a[1]))
end

@library function Base.inv(a::EuclideanRingResidueRingElem{FqPolyRingElem})::EuclideanRingResidueRingElem{FqPolyRingElem}
    @requires residue(a) && prime_characteristic(a[1]) &&
              polygcd(coefficients(representative(a)), coefficients(modulus(a)), a[1]) == BigInt[1]
    @ensures same_residue_ring(result, a) &&
             polyrem(mulmod(coefficients(representative(a)), coefficients(representative(result)), a[1]),
                     coefficients(modulus(a)), a[1]) == BigInt[1]
end

@library function Hecke.modulus(quotient::EuclideanRingResidueRing{FqPolyRingElem})::FqPolyRingElem
    @requires residue_modulus(quotient)
    @ensures result == quotient
end
