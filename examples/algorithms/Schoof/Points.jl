# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const Coordinate = EuclideanRingResidueRingElem{FqPolyRingElem}
const Point = Tuple{Bool,Coordinate,Coordinate}

struct Algebra
    modulus::FqPolyRingElem
    a::Coordinate
    b::Coordinate
    cubic::Coordinate
end

@spec residue_sum(x::Vector{BigInt}, z::Vector{BigInt}) =
    reduce(modulus(x), addmod(coefficients(representative(x)), coefficients(representative(z)), x[1]))

@spec residue_difference(x::Vector{BigInt}, z::Vector{BigInt}) =
    reduce(modulus(x), submod(coefficients(representative(x)), coefficients(representative(z)), x[1]))

@spec residue_product(x::Vector{BigInt}, z::Vector{BigInt}) =
    reduce(modulus(x), mulmod(coefficients(representative(x)), coefficients(representative(z)), x[1]))

@spec residue_multiple(n::Int64, x::Vector{BigInt}) =
    reduce(modulus(x), scalemod(mod(n, x[1]), coefficients(representative(x)), x[1]))

@spec residue_negation(x::Vector{BigInt}) =
    reduce(modulus(x), submod(BigInt[], coefficients(representative(x)), x[1]))

@spec residue_unit(x::Vector{BigInt}) =
    polygcd(coefficients(representative(x)), coefficients(modulus(x)), x[1]) == BigInt[1]

@spec coordinate(h::Vector{BigInt}, x::Vector{BigInt}) = residue(x) && modulus(x) == h

@spec curve_algebra(h::Vector{BigInt}, a::Vector{BigInt}, b::Vector{BigInt}, cubic::Vector{BigInt}) =
    residue_modulus(h) && prime_characteristic(h[1]) && h[1] != 2 &&
    coordinate(h, a) && coordinate(h, b) && coordinate(h, cubic) && residue_unit(cubic)

@spec on_curve(a::Vector{BigInt}, b::Vector{BigInt}, cubic::Vector{BigInt}, x::Vector{BigInt}, u::Vector{BigInt}) =
    residue_product(cubic, residue_product(u, u)) ==
    residue_sum(residue_sum(residue_product(x, residue_product(x, x)), residue_product(a, x)), b)

@spec curve_point(h::Vector{BigInt}, a::Vector{BigInt}, b::Vector{BigInt}, cubic::Vector{BigInt},
                  finite::Bool, x::Vector{BigInt}, u::Vector{BigInt}) =
    coordinate(h, x) && coordinate(h, u) && (!finite || on_curve(a, b, cubic, x, u))

@spec proper_factor(h::Vector{BigInt}, factor::Vector{BigInt}) =
    residue_modulus(factor) && same_ring(h, factor) && length(factor) < length(h) &&
    polyrem(coefficients(h), coefficients(factor), h[1]) == BigInt[]

@spec chord(cubic::Vector{BigInt}, x::Vector{BigInt}, u::Vector{BigInt}, z::Vector{BigInt}, v::Vector{BigInt},
            w::Vector{BigInt}, t::Vector{BigInt}) =
    residue_unit(residue_difference(z, x)) &&
    residue_product(residue_product(residue_difference(z, x), residue_difference(z, x)),
                    residue_sum(residue_sum(w, x), z)) ==
        residue_product(cubic, residue_product(residue_difference(v, u), residue_difference(v, u))) &&
    residue_product(residue_difference(z, x), residue_sum(t, u)) ==
        residue_product(residue_difference(v, u), residue_difference(x, w))

@spec tangent(a::Vector{BigInt}, cubic::Vector{BigInt}, x::Vector{BigInt}, u::Vector{BigInt},
              w::Vector{BigInt}, t::Vector{BigInt}) =
    residue_unit(residue_product(residue_multiple(2, cubic), u)) &&
    residue_product(residue_product(residue_product(residue_multiple(2, cubic), u),
                                    residue_product(residue_multiple(2, cubic), u)),
                    residue_sum(residue_sum(w, x), x)) ==
        residue_product(cubic, residue_product(residue_sum(residue_multiple(3, residue_product(x, x)), a),
                                               residue_sum(residue_multiple(3, residue_product(x, x)), a))) &&
    residue_product(residue_product(residue_multiple(2, cubic), u), residue_sum(t, u)) ==
        residue_product(residue_sum(residue_multiple(3, residue_product(x, x)), a), residue_difference(x, w))

function reciprocal(algebra::Algebra, d::Coordinate)
    factor = gcd(Hecke.lift(d), algebra.modulus)
    Hecke.degree(factor) == 0 && return (true, inv(d), factor)
    Hecke.degree(factor) < Hecke.degree(algebra.modulus) || error("zero denominator")
    return (false, d, factor)
end

function add(algebra::Algebra, left::Point, right::Point)
    @requires curve_algebra(algebra.modulus, algebra.a, algebra.b, algebra.cubic) &&
              curve_point(algebra.modulus, algebra.a, algebra.b, algebra.cubic, left[1], left[2], left[3]) &&
              curve_point(algebra.modulus, algebra.a, algebra.b, algebra.cubic, right[1], right[2], right[3])
    @ensures result[1] ?
             curve_point(algebra.modulus, algebra.a, algebra.b, algebra.cubic, result[2], result[3], result[4]) &&
             (!left[1] ? result[2] == right[1] && result[3] == right[2] && result[4] == right[3] :
              !right[1] ? result[2] == left[1] && result[3] == left[2] && result[4] == left[3] :
              left[2] == right[2] && left[3] == residue_negation(right[3]) ? !result[2] :
              left[2] == right[2] ?
                  result[2] && left[3] == right[3] &&
                  tangent(algebra.a, algebra.cubic, left[2], left[3], result[3], result[4]) :
                  result[2] && chord(algebra.cubic, left[2], left[3], right[2], right[3], result[3], result[4])) :
             proper_factor(algebra.modulus, result[5])
    left[1] || return (true, right[1], right[2], right[3], algebra.modulus)
    right[1] || return (true, left[1], left[2], left[3], algebra.modulus)
    _, x, u = left
    _, z, v = right
    if x == z
        u == -v && return (true, false, x, u, algebra.modulus)
        if u != v
            unit, _, factor = reciprocal(algebra, u - v)
            unit && error("inconsistent ordinates")
            return (false, true, x, u, factor)
        end
        unit, inverse, factor = reciprocal(algebra, (2*algebra.cubic)*u)
        unit || return (false, true, x, u, factor)
        slope = (3*(x*x) + algebra.a) * inverse
    else
        unit, inverse, factor = reciprocal(algebra, z - x)
        unit || return (false, true, x, u, factor)
        slope = (v - u) * inverse
    end
    w = algebra.cubic*(slope*slope) - x - z
    return (true, true, w, slope*(x - w) - u, algebra.modulus)
end

function multiple(algebra::Algebra, n::Int64, point::Point)
    @requires curve_algebra(algebra.modulus, algebra.a, algebra.b, algebra.cubic) && n >= 0 &&
              curve_point(algebra.modulus, algebra.a, algebra.b, algebra.cubic, point[1], point[2], point[3])
    @ensures result[1] ?
             curve_point(algebra.modulus, algebra.a, algebra.b, algebra.cubic, result[2], result[3], result[4]) :
             proper_factor(algebra.modulus, result[5])
    accumulator = (false, point[2], point[3])
    while n > 0
        if isodd(n)
            found, finite, x, u, factor = add(algebra, accumulator, point)
            found || return (false, finite, x, u, factor)
            accumulator = (finite, x, u)
        end
        n >>= 1
        if n > 0
            found, finite, x, u, factor = add(algebra, point, point)
            found || return (false, finite, x, u, factor)
            point = (finite, x, u)
        end
    end
    return (true, accumulator[1], accumulator[2], accumulator[3], algebra.modulus)
end
