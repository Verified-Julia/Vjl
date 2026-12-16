# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function zz_gcd_steps(a::BigInt, b::BigInt, steps::BigInt)
    @decreases steps
    return b == 0 || steps <= 0 ? a : zz_gcd_steps(b, mod(a, b), steps - 1)
end

@spec zz_gcd(a::BigInt, b::BigInt) = zz_gcd_steps(abs(a), abs(b), abs(b))

@library function Base.gcd(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @ensures result == zz_gcd(a, b)
end

@library function Base.lcm(a::ZZRingElem, b::ZZRingElem)::ZZRingElem
    @ensures result == (a == 0 || b == 0 ? big(0) : div(abs(a * b), zz_gcd(a, b)))
end
