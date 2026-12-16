# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Probe
    algebra::Algebra
    frobenius::Point
    target::Point
    current::Point
end

function prepare(p::Int64, a::Int64, b::Int64, modulus::BigInt)::Tuple{BigInt,Probe,BigInt}
    ell = 3
    while ell == p || mod(modulus, ell) == 0
        ell = Int(Hecke.next_prime(Hecke.ZZRingElem(ell)))
    end
    field = Hecke.GF(p)
    curve = Hecke.elliptic_curve(field, [field(a), field(b)])
    ring, x = Hecke.polynomial_ring(field, :x; cached = false)
    h = Hecke.divpol_g_short(curve, ell, x)
    while true
        quotient, _ = Hecke.residue_ring(ring, h)
        z = quotient(x)
        cubic = quotient(x^3 + field(a)*x + field(b))
        algebra = Algebra(Hecke.modulus(quotient), quotient(field(a)*x^0), quotient(field(b)*x^0), cubic)
        frobenius = (true, z^p, cubic^div(p-1, 2))
        twice = (true, frobenius[2]^p, frobenius[3]^p * frobenius[3])
        found, finite, w, t, factor = multiple(algebra, mod(p, ell), (true, z, quotient(x^0)))
        if found
            found, finite, w, t, factor = add(algebra, twice, (finite, w, t))
            found &&
                return big(ell), Probe(algebra, frobenius, (finite, w, t), (false, z, z)), invmod(modulus, big(ell))
        end
        h = factor
    end
end

at_target(probe::Probe) =
    probe.current[1] == probe.target[1] &&
    (!probe.current[1] || (probe.current[2] == probe.target[2] && probe.current[3] == probe.target[3]))

function advance(probe::Probe)::Probe
    found, finite, w, t, _ = add(probe.algebra, probe.current, probe.frobenius)
    found || error("split factor")
    return Probe(probe.algebra, probe.frobenius, probe.target, (finite, w, t))
end
