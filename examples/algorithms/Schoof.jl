# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

include("../contracts/Hecke/FqPoly.jl")
include("../contracts/Hecke/FqResidue.jl")
include("../contracts/Hecke/EllipticCurve.jl")
include("../contracts/Nemo/ZZRingElem.jl")
include("../contracts/Nemo/ZZRingElemMachine.jl")
include("../contracts/Nemo/ZZRingElemComparison.jl")
include("../contracts/Nemo/ZZRingElemDivrem.jl")
include("../contracts/Nemo/ZZRingElemGcd.jl")
include("../contracts/Nemo/ZZRingElemSqrt.jl")
include("../contracts/Nemo/ZZRingElemPrime.jl")
include("Schoof/Integers.jl")
include("Schoof/Points.jl")
include("Schoof/HeckeResidue.jl")

@spec prime_field(p::Int64) = p >= 5 && all(d -> mod(p, d) != 0, 2:p-1)

@spec cardinality(p::Int64, a::Int64, b::Int64) =
    1 + sum(count(y -> mod(BigInt(y)*y - BigInt(x)*x*x - BigInt(a)*x - b, p) == 0, 0:p-1) for x in 0:p-1)

@spec cubic_roots(p::Int64, a::Int64, b::Int64) =
    count(x -> mod(-BigInt(x)*x*x - BigInt(a)*x - b, p) == 0, 0:p-1)

@spec curve_input(p::Int64, a::Int64, b::Int64) =
    prime_field(p) && 0 <= a < p && 0 <= b < p &&
    mod(4*BigInt(a)*a*a + 27*BigInt(b)*b, p) != 0

function root_degree(p::Int64, a::Int64, b::Int64)
    @requires curve_input(p, a, b)
    @ensures result == cubic_roots(p, a, b)
    field = Hecke.GF(p)
    _, x = Hecke.polynomial_ring(field, :x; cached = false)
    cubic = x^3 + field(a)*x + field(b)
    return big(Hecke.degree(gcd(cubic, powermod(x, p, cubic) - x)))
end

function trace_residue(probe::Probe)
    current = probe
    candidate = big(0)
    while !at_target(current)
        current = advance(current)
        candidate += 1
    end
    return candidate
end

function schoof(p::Int64, a::Int64, b::Int64)
    @requires curve_input(p, a, b)
    @ensures result == cardinality(p, a, b)
    modulus = big(2)
    order = mod(1 + root_degree(p, a, b), modulus)
    while modulus <= big(p)*p + 1
        ell, probe, inverse = prepare(p, a, b, modulus)
        trace = trace_residue(probe)
        digit = mod((big(p) + 1 - trace - order) * inverse, ell)
        order += modulus * digit
        modulus *= ell
    end
    return order
end
