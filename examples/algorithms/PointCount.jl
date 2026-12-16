# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec is_prime(p::Int64) = p >= 2 && all(d -> mod(p, d) != 0, 2:p-1)

@spec rhs(x::Int64, a::Int64, b::Int64, p::Int64) = mod(x * x * x + a * x + b, p)

@spec naive_count(p::Int64, a::Int64, b::Int64) =
    1 + sum(count(y -> mod(y * y, p) == rhs(x, a, b, p), 0:p-1) for x in 0:p-1)

function power_mod(r::Int64, e::Int64, p::Int64)
    @requires 0 <= r < p && e >= 0 && 2 <= p <= 3037000499
    @ensures 0 <= result < p
    result = 1
    base = r
    k = e
    while k > 0
        if mod(k, 2) == 1
            result = mod(result * base, p)
        end
        base = mod(base * base, p)
        k = fld(k, 2)
    end
    return result
end

function point_count(p::Int64, a::Int64, b::Int64)
    @requires is_prime(p) && 3 <= p <= 1048576 && 0 <= a < p && 0 <= b < p &&
              mod(4 * a * a * a + 27 * b * b, p) != 0
    @ensures result == naive_count(p, a, b)
    count = 1
    x = 0
    while x < p
        r = mod(x * x * x + a * x + b, p)
        if r == 0
            count += 1
        elseif power_mod(r, fld(p - 1, 2), p) == 1
            count += 2
        end
        x += 1
    end
    return count
end
