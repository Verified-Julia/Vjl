# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

import Hecke: EllipticCurve

@model EllipticCurve{FqFieldElem} Tuple{BigInt,BigInt,BigInt,BigInt}

@spec two_torsion(a::BigInt, b::BigInt, p::BigInt) =
    trim([mod(4*b, p), mod(4*a, p), mod(0, p), mod(4, p)])

@spec third_division(a::BigInt, b::BigInt, p::BigInt) =
    trim([mod(-a*a, p), mod(12*b, p), mod(6*a, p), mod(0, p), mod(3, p)])

@spec fourth_division(a::BigInt, b::BigInt, p::BigInt) =
    trim([mod(-2*a*a*a - 16*b*b, p), mod(-8*a*b, p), mod(-10*a*a, p), mod(40*b, p), mod(10*a, p), mod(0, p),
          mod(2, p)])

@spec even_division(lowest::Vector{BigInt}, lower::Vector{BigInt}, middle::Vector{BigInt}, upper::Vector{BigInt},
                    uppermost::Vector{BigInt}, p::BigInt) =
    mulmod(middle, submod(mulmod(uppermost, mulmod(lower, lower, p), p),
                          mulmod(lowest, mulmod(upper, upper, p), p), p), p)

@spec odd_division(scale::Vector{BigInt}, lower::Vector{BigInt}, middle::Vector{BigInt}, upper::Vector{BigInt},
                   uppermost::Vector{BigInt}, scale_first::Bool, p::BigInt) =
    scale_first ?
        submod(mulmod(scale, mulmod(uppermost, mulmod(middle, mulmod(middle, middle, p), p), p), p),
               mulmod(lower, mulmod(upper, mulmod(upper, upper, p), p), p), p) :
        submod(mulmod(uppermost, mulmod(middle, mulmod(middle, middle, p), p), p),
               mulmod(scale, mulmod(lower, mulmod(upper, mulmod(upper, upper, p), p), p), p), p)

@spec small_division(a::BigInt, b::BigInt, n::Int64, p::BigInt) =
    n <= 0 ? BigInt[] : n <= 2 ? trim([mod(1, p)]) : n == 3 ? third_division(a, b, p) : fourth_division(a, b, p)

@spec division_step(a::BigInt, b::BigInt, lowest::Vector{BigInt}, lower::Vector{BigInt}, middle::Vector{BigInt},
                    upper::Vector{BigInt}, uppermost::Vector{BigInt}, n::Int64, p::BigInt) =
    mod(n, 2) == 0 ? even_division(lowest, lower, middle, upper, uppermost, p) :
        odd_division(mulmod(two_torsion(a, b, p), two_torsion(a, b, p), p), lower, middle, upper, uppermost,
                     mod(div(n, 2), 2) == 0, p)

@spec function division_coefficients(a::BigInt, b::BigInt, n::Int64, p::BigInt)
    @decreases n
    return n <= 4 ? small_division(a, b, n, p) :
        division_step(a, b, division_coefficients(a, b, div(n, 2) - 2, p), division_coefficients(a, b, div(n, 2) - 1, p),
                      division_coefficients(a, b, div(n, 2), p), division_coefficients(a, b, div(n, 2) + 1, p),
                      division_coefficients(a, b, div(n, 2) + 2, p), n, p)
end

@library function Hecke.elliptic_curve(field::FqField, x::Vector{FqFieldElem})::EllipticCurve{FqFieldElem}
    @requires field[1] >= 2 && length(x) == 2 &&
              all(k -> x[k][1] == field[1] && x[k][2] == field[2] && 0 <= x[k][3] < field[1], 1:2) &&
              mod(16 * (4 * x[1][3]^3 + 27 * x[2][3]^2), field[1]) != 0
    @ensures result == (field[1], field[2], x[1][3], x[2][3])
end

@library function Hecke.divpol_g_short(curve::EllipticCurve{FqFieldElem}, n::Int64, x::FqPolyRingElem)::FqPolyRingElem
    @requires curve[1] >= 2 && 0 <= curve[3] < curve[1] && 0 <= curve[4] < curve[1] &&
              1 <= n <= typemax(Int32) && length(x) == 5 && x == [curve[1], curve[2], x[3], 0, 1]
    @ensures result == in_ring(x, division_coefficients(curve[3], curve[4], n, curve[1]))
end
