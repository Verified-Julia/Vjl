# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function round_binary64(num::BigInt, den::BigInt)
    @requires den > 0
    @ensures !isnan(result)
    @ensures isfinite(result) == (abs(num) < den * (big(2)^1024 - big(2)^970))
    @ensures !isfinite(result) || abs(VjlReal(result) - VjlReal(num) / den) <= abs(VjlReal(num) / den) / 2^53 + VjlReal(1) / big(2)^1075
    @ensures (result < 0.0 || isequal(result, -0.0)) == (num < 0)
    if abs(num) >= den * (big(2)^1024 - big(2)^970)
        return num < 0 ? -Inf : Inf
    end
    scaled = abs(num) * big(2)^1074
    lo = 0
    hi = 2046
    while hi - lo > 1
        mid = lo + (hi - lo) ÷ 2
        if den * big(2)^(52 + mid) <= scaled
            lo = mid
        else
            hi = mid
        end
    end
    step = den * big(2)^lo
    mantissa = fld(scaled, step)
    twice_rem = 2 * mod(scaled, step)
    if twice_rem > step || (twice_rem == step && mod(mantissa, 2) == 1)
        mantissa += 1
    end
    sign = num < 0 ? big(2)^63 : big(0)
    magnitude = big(lo) * big(2)^52 + mantissa
    word = sign + magnitude
    return reinterpret(Float64, UInt64(word))
end
