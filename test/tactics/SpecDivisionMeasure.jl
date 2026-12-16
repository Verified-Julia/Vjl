# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec function floored_gcd(a::BigInt, b::BigInt)
    @decreases abs(b)
    return b == 0 ? abs(a) : floored_gcd(b, mod(a, b))
end

@spec function truncated_gcd(a::BigInt, b::BigInt)
    @decreases abs(b)
    return b == 0 ? abs(a) : truncated_gcd(b, rem(a, b))
end

@spec function halvings(n::Int64)
    @decreases n
    return n <= 0 ? 0 : 1 + halvings(div(n, 2))
end

@spec function floored_halvings(n::Int64)
    @decreases n
    return n <= 0 ? 0 : 1 + floored_halvings(fld(n, 2))
end

function gcds(a::BigInt, b::BigInt, n::Int64)
    @ensures result == (floored_gcd(a, b), truncated_gcd(a, b), halvings(n), floored_halvings(n))
    return (floored_gcd(a, b), truncated_gcd(a, b), halvings(n), floored_halvings(n))
end
