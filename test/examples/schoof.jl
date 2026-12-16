# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

using VJL
using Test
import Hecke
include(joinpath(@__DIR__, "..", "..", "examples", "algorithms", "Schoof.jl"))

@testset "Hecke Schoof residues and reconstruction" begin
    for p in (5, 7, 11, 13), a in 0:p-1, b in 0:p-1
        iszero(mod(4*a^3 + 27*b^2, p)) && continue
        count = cardinality(p, a, b)
        @test schoof(p, a, b) == count
        @test root_degree(p, a, b) == cubic_roots(p, a, b)
        modulus = big(2)
        while modulus <= p*p + 1
            ell, probe, inverse = prepare(p, a, b, modulus)
            trace = trace_residue(probe)
            current = probe
            for c in 0:trace-1
                @test !at_target(current)
                current = advance(current)
            end
            @test at_target(current)
            @test mod(p + 1 - count, ell) == mod(trace, ell)
            @test mod(modulus * inverse, ell) == 1
            @test ell != p
            modulus *= ell
        end
    end
    _, split_probe, _ = prepare(7, 0, 1, big(2))
    @test Hecke.degree(split_probe.algebra.modulus) == 1
    field = Hecke.GF(65537)
    curve = Hecke.elliptic_curve(field, [field(2), field(3)])
    @test schoof(65537, 2, 3) == Hecke.order_via_schoof(curve)
    @test schoof(101, 2, 3) == cardinality(101, 2, 3)
end

coefficient_list(f) = BigInt[BigInt(Hecke.lift(Hecke.ZZ, Hecke.coeff(f, i))) for i in 0:Hecke.degree(f)]

@testset "Nemo prime field polynomial contracts" begin
    for p in (2, 3, 5, 7, 13, 101)
        field = Hecke.GF(p)
        ring, x = Hecke.polynomial_ring(field, :x; cached = false)
        modulus = big(p)
        @test coefficient_list(x) == [0, 1]
        polynomials = [zero(ring), one(ring), x, x + 1, ring(p - 1), x^2 + x + 1, x^3 + 2x + 3,
                       (p - 1)*x^4 + x, x^5 - x, 3x^2, x^7 + x^3 + 1]
        for f in polynomials
            c = coefficient_list(f)
            @test Hecke.degree(f) == length(c) - 1
            @test canonical(c, modulus)
            @test prime_field_poly([modulus; 0; 0; c])
            for n in 0:5
                @test coefficient_list(f^n) == powcoeffs(c, n, modulus)
            end
            for a in (0, 1, 2, p - 1, -3, typemin(Int64), typemax(Int64))
                value = mod(big(a), modulus)
                @test BigInt(Hecke.lift(Hecke.ZZ, field(a))) == value
                @test coefficient_list(field(a)*f) == scalemod(value, c, modulus)
                @test coefficient_list(f + field(a)) == addmod(c, [value], modulus)
            end
            for g in polynomials
                d = coefficient_list(g)
                @test coefficient_list(f + g) == addmod(c, d, modulus)
                @test coefficient_list(f - g) == submod(c, d, modulus)
                @test coefficient_list(f*g) == mulmod(c, d, modulus)
                @test coefficient_list(gcd(f, g)) == polygcd(c, d, modulus)
                iszero(g) && continue
                @test coefficient_list(rem(f, g)) == polyrem(c, d, modulus)
                for n in (0, 1, 2, 3, p, 2p + 1)
                    @test coefficient_list(powermod(f, n, g)) == powmod(c, n, d, modulus)
                end
            end
        end
    end
    @test Hecke.GF(7) === Hecke.GF(7)
    @test_throws Exception Hecke.GF(6)
    field = Hecke.GF(7; cached = false)
    other_field = Hecke.GF(7; cached = false)
    @test field != other_field
    ring, x = Hecke.polynomial_ring(field, :x; cached = false)
    other_ring, y = Hecke.polynomial_ring(field, :x; cached = false)
    @test ring != other_ring
    @test_throws ErrorException x + y
    @test_throws ErrorException x - y
    @test_throws ErrorException gcd(x, y)
    @test_throws ErrorException powermod(x, 2, y)
    @test_throws ErrorException other_field(3)*x
    @test_throws ErrorException x + other_field(3)
    @test_throws DomainError x^-1
    @test Hecke.degree(zero(ring)) == -1
    @test !canonical(BigInt[1, 0], big(7)) && !canonical(BigInt[7], big(7)) && !canonical(BigInt[-1], big(7))
    @test canonical(BigInt[], big(7))
end

poly_model(f) = BigInt[BigInt(Hecke.characteristic(Hecke.base_ring(f))); 0; 0; coefficient_list(f)]
residue_model(a) = BigInt[poly_model(Hecke.modulus(a))[1:3]; Hecke.degree(Hecke.modulus(a)) + 1;
                          coefficient_list(Hecke.modulus(a)); coefficient_list(Hecke.lift(a))]

@testset "Nemo residue ring contracts" begin
    for p in (2, 3, 7, 13)
        field = Hecke.GF(p)
        ring, x = Hecke.polynomial_ring(field, :x; cached = false)
        polynomials = [zero(ring), one(ring), x, x + 1, x^2 + x + 1, x^3 + 2x + 3, (p - 1)*x^4 + x, x^5 - x,
                       x^7 + x^3 + 1]
        for h in (x, x + 1, x^2 + 1, 3x^3 + 2x + 1, x^4 + x + 1, (x + 1)*(x^2 + x + 1), x^2)
            Hecke.degree(h) >= 1 || continue
            quotient, _ = Hecke.residue_ring(ring, h)
            monic_modulus = in_ring(poly_model(h), monic(coefficients(poly_model(h)), big(p)))
            @test poly_model(Hecke.modulus(quotient)) == monic_modulus
            @test residue_modulus(monic_modulus)
            @test quotient === Hecke.residue_ring(ring, h)[1]
            @test p == 2 || quotient === Hecke.residue_ring(ring, 2h)[1]
            elements = [quotient(f) for f in polynomials]
            for (f, a) in zip(polynomials, elements)
                model = residue_model(a)
                @test residue(model)
                @test model == reduce(monic_modulus, coefficients(poly_model(f)))
                @test modulus(model) == monic_modulus
                @test poly_model(Hecke.lift(a)) == representative(model)
                c = coefficients(representative(model))
                g = coefficients(monic_modulus)
                @test residue_model(-a) == reduce(monic_modulus, submod(BigInt[], c, big(p)))
                for n in (0, 1, 2, 3, p, 2p + 1, 50)
                    @test residue_model(a^n) == reduce(monic_modulus, powmod(c, n, g, big(p)))
                end
                for n in (0, 1, 2, 3, -1, p, typemin(Int64), typemax(Int64))
                    @test residue_model(n*a) == reduce(monic_modulus, scalemod(mod(n, big(p)), c, big(p)))
                end
                if polygcd(c, g, big(p)) == BigInt[1]
                    inverse = residue_model(inv(a))
                    @test same_residue_ring(inverse, model)
                    @test polyrem(mulmod(c, coefficients(representative(inverse)), big(p)), g, big(p)) == BigInt[1]
                else
                    @test_throws Hecke.NotInvertibleError inv(a)
                end
                for b in elements
                    other = residue_model(b)
                    d = coefficients(representative(other))
                    @test same_residue_ring(model, other)
                    @test (a == b) == (model == other)
                    @test residue_model(a + b) == reduce(monic_modulus, addmod(c, d, big(p)))
                    @test residue_model(a - b) == reduce(monic_modulus, submod(c, d, big(p)))
                    @test residue_model(a*b) == reduce(monic_modulus, mulmod(c, d, big(p)))
                end
            end
        end
    end
    field = Hecke.GF(7)
    ring, x = Hecke.polynomial_ring(field, :x; cached = false)
    other_ring, y = Hecke.polynomial_ring(field, :x; cached = false)
    quotient, _ = Hecke.residue_ring(ring, x^2 + 1)
    other_quotient, _ = Hecke.residue_ring(ring, x^2 + 2)
    foreign_quotient, _ = Hecke.residue_ring(other_ring, y^2 + 1)
    @test_throws ErrorException quotient(y)
    @test_throws ErrorException quotient(x) + other_quotient(x)
    @test_throws ErrorException quotient(x) - other_quotient(x)
    @test_throws ErrorException quotient(x)*other_quotient(x)
    @test_throws ErrorException quotient(x) + foreign_quotient(y)
    @test_throws ErrorException quotient(x) == foreign_quotient(y)
    @test_throws DomainError Hecke.residue_ring(ring, zero(ring))
    @test_throws Hecke.NotInvertibleError quotient(x + 0*x)^0 * inv(quotient(zero(ring)))
    @test !residue(BigInt[7, 0, 0, 2, 0, 1, 0, 1])
    @test !residue(BigInt[7, 0, 0, 2, 0, 2])
    @test residue(BigInt[7, 0, 0, 2, 0, 1])
end

function point_holds(algebra, finite, x, u)
    h = poly_model(algebra.modulus)
    return curve_point(h, residue_model(algebra.a), residue_model(algebra.b), residue_model(algebra.cubic),
                       finite, residue_model(x), residue_model(u))
end

function add_holds(algebra, left, right, result)
    h = poly_model(algebra.modulus)
    a, cubic = residue_model(algebra.a), residue_model(algebra.cubic)
    result[1] || return proper_factor(h, poly_model(result[5]))
    point_holds(algebra, result[2], result[3], result[4]) || return false
    x, u, z, v = residue_model.((left[2], left[3], right[2], right[3]))
    w, t = residue_model(result[3]), residue_model(result[4])
    left[1] || return result[2] == right[1] && w == z && t == v
    right[1] || return result[2] == left[1] && w == x && t == u
    x == z && u == residue_negation(v) && return !result[2]
    x == z && return result[2] && u == v && tangent(a, cubic, x, u, w, t)
    return result[2] && chord(cubic, x, u, z, v, w, t)
end

@testset "Point addition contracts" begin
    splits = 0
    sums = 0
    for p in (5, 7, 11, 13), a in 0:p-1, b in 0:p-1, ell in (3, 5)
        iszero(mod(4*a^3 + 27*b^2, p)) && continue
        ell == p && continue
        field = Hecke.GF(p)
        ring, x = Hecke.polynomial_ring(field, :x; cached = false)
        curve = Hecke.elliptic_curve(field, [field(a), field(b)])
        h, _, _ = Hecke.division_polynomial_univariate(curve, ell, x)
        quotient, _ = Hecke.residue_ring(ring, h)
        z = quotient(x)
        cubic = quotient(x^3 + field(a)*x + field(b))
        algebra = Algebra(Hecke.modulus(quotient), quotient(field(a)*x^0), quotient(field(b)*x^0), cubic)
        model = poly_model(algebra.modulus)
        @test curve_algebra(model, residue_model(algebra.a), residue_model(algebra.b), residue_model(cubic))
        generic = (true, z, quotient(x^0))
        frobenius = (true, z^p, cubic^div(p-1, 2))
        @test point_holds(algebra, generic...)
        @test point_holds(algebra, frobenius...)
        points = Point[generic, frobenius, (false, z, z), (true, z, -quotient(x^0))]
        for n in 0:ell+1
            result = multiple(algebra, n, generic)
            @test result[1] ? point_holds(algebra, result[2], result[3], result[4]) :
                              proper_factor(model, poly_model(result[5]))
            result[1] ? push!(points, (result[2], result[3], result[4])) : (splits += 1)
        end
        for left in points, right in points
            result = add(algebra, left, right)
            @test add_holds(algebra, left, right, result)
            result[1] ? (sums += 1) : (splits += 1)
        end
    end
    @test splits > 0
    @test sums > 0
end

include(joinpath(@__DIR__, "..", "..", "examples", "contracts", "Hecke", "EllipticCurve.jl"))
include(joinpath(@__DIR__, "..", "..", "examples", "algorithms", "Schoof", "Integers.jl"))

@testset "Elliptic curve contracts" begin
    curves = 0
    for p in (2, 3, 5, 7, 11, 13, 101), a in 0:min(p-1, 6), b in 0:min(p-1, 6)
        field = Hecke.GF(p)
        ring, x = Hecke.polynomial_ring(field, :x; cached = false)
        coefficients_model = [(big(p), big(0), big(a)), (big(p), big(0), big(b))]
        regular = mod(16 * (4 * coefficients_model[1][3]^3 + 27 * coefficients_model[2][3]^2), p) != 0
        if !regular
            @test_throws Exception Hecke.elliptic_curve(field, [field(a), field(b)])
            continue
        end
        curve = Hecke.elliptic_curve(field, [field(a), field(b)])
        curves += 1
        @test Hecke.base_field(curve) === field
        @test Hecke.a_invariants(curve) == (field(0), field(0), field(0), field(a), field(b))
        for n in 1:14
            @test coefficient_list(Hecke.divpol_g_short(curve, n, x)) == division_coefficients(big(a), big(b), n, big(p))
            n % 2 == 1 && @test Hecke.division_polynomial_univariate(curve, n, x)[1] == Hecke.divpol_g_short(curve, n, x)
        end
    end
    @test curves > 0
    field = Hecke.GF(7)
    @test Hecke.is_short_weierstrass_model(Hecke.elliptic_curve(field, [field(2), field(3)]))
end

@testset "Modular inverse contract" begin
    admitted = 0
    for m in big(2):big(30), a in big(-20):big(40)
        if any(r -> mod(a * r, m) == 1, 0:m-1)
            admitted += 1
            result = invmod(a, m)
            @test 0 <= result < m && mod(a * result, m) == 1
        else
            @test_throws DomainError invmod(a, m)
        end
    end
    @test admitted > 0
end
