# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using Nemo

@model ZZRingElem BigInt
@model ZZPolyRingElem Vector{BigInt}
@model ZZPolyRing Nothing

const MAX_COEFFICIENTS = div(typemax(Int) - 2, Base.elsize(Vector{ZZRingElem}))

@spec function trim(p::Vector{BigInt})
    @decreases length(p)
    return isempty(p) || p[end] != 0 ? p : trim(p[1:end-1])
end

@spec polymul(p::Vector{BigInt}, q::Vector{BigInt}) =
    isempty(p) || isempty(q) ? BigInt[] :
    [sum(p[j] * q[k - j + 1] for j in max(1, k - length(q) + 1):min(k, length(p))) for k in 1:length(p)+length(q)-1]

@library function polynomial_ring(R::ZZRing; cached::Bool)::Tuple{ZZPolyRing,ZZPolyRingElem}
end

@library function (R::ZZPolyRing)(a::Vector{ZZRingElem})::ZZPolyRingElem
    @ensures result == trim(a)
end

@library function Base.:*(p::ZZPolyRingElem, q::ZZPolyRingElem)::ZZPolyRingElem
    @requires length(p) + length(q) <= MAX_COEFFICIENTS + 1
    @ensures result == trim(polymul(p, q))
end

@library function Base.collect(c::Nemo.AbstractAlgebra.PolyCoeffs{ZZPolyRingElem})::Vector{ZZRingElem}
    @requires length(c.f) <= MAX_COEFFICIENTS
    @ensures result == c.f
end

function convolution(a::Vector{ZZRingElem}, b::Vector{ZZRingElem})
    @requires length(a) + length(b) <= MAX_COEFFICIENTS + 1
    @ensures result == (isempty(a) || isempty(b) ? ZZRingElem[] : trim(polymul(trim(a), trim(b))))
    (isempty(a) || isempty(b)) && return ZZRingElem[]
    R, _ = polynomial_ring(parent(a[1]); cached = false)
    return collect(coefficients(R(a) * R(b)))
end
