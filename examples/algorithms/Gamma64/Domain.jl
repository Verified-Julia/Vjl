# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

import Base: decompose

@spec function gamma_negative_integer(x::Float64)
    binary_significand = decompose(x)[1]
    binary_exponent = decompose(x)[2]
    return isfinite(x) && x < 0.0 &&
           (binary_exponent >= 0 || mod(binary_significand, big(2)^(-binary_exponent)) == 0)
end

@spec function gamma_accurate(y::Float64, reference::VjlReal)
    magnitude = abs(reference)
    relative_margin = VjlReal(1) / 2^54
    overflow_midpoint = 2^1024 - 2^970
    negative = y < 0.0 || isequal(y, -0.0)
    return !isnan(y) && negative == (reference < 0) && if isfinite(y)
        half_subnormal = VjlReal(1) / 2^1075
        error_bound = magnitude / 2^52 + half_subnormal
        abs(VjlReal(y) - reference) <= error_bound && magnitude * (1 - relative_margin) < overflow_midpoint
    else
        overflow_midpoint <= magnitude * (1 + relative_margin)
    end
end

function gamma_from_dyadic(numerator::BigInt, denominator::BigInt)
    k = fld(numerator, denominator)
    p = numerator - k*denominator
    if k <= 0 && p == 0
        return NaN
    end
    if k >= 172
        return Inf
    end
    if k < -512
        return mod(k, 2) == 1 ? -0.0 : 0.0
    end
    a, d = gamma_reduced_ratio(Int64(k), p, denominator)
    return round_binary64(a, d)
end

function gamma64(x::Float64)
    @ensures if x == 0.0
        isequal(result, isequal(x, -0.0) ? -Inf : Inf)
    elseif isnan(x) || isequal(x, -Inf) || gamma_negative_integer(x)
        isnan(result)
    elseif isequal(x, Inf)
        isequal(result, Inf)
    else
        gamma_accurate(result, gamma(VjlReal(x)))
    end
    if isnan(x)
        return x
    end
    if !isfinite(x)
        return isequal(x, Inf) ? Inf : NaN
    end
    if x == 0.0
        return isequal(x, -0.0) ? -Inf : Inf
    end
    m, e, s = decompose(x)
    if e >= 0
        numerator = (big(s) * m) * big(2)^e
        denominator = big(1)
    else
        numerator = big(s) * m
        denominator = big(2)^(-e)
    end
    return gamma_from_dyadic(numerator, denominator)
end
