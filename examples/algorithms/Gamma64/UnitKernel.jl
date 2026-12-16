# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

const GAMMA_LOG_TWO_FIXED = Int128(0xb17217f7d1cf79abc9e3b398)
const GAMMA_INV_E_NUMERATOR = 133877442384
const GAMMA_INV_E_DENOMINATOR = 363916618873

function gamma_unit_fixed(p::BigInt, q::BigInt)
    @requires 0 <= p <= q && q > 0
    @ensures abs(VjlReal(result) / 2^96 - gamma(1 + VjlReal(p) / q)) <= VjlReal(1) / 2^55
    scale = big(2)^96
    series = big(0)
    j = 256
    while j > 0
        series = fld(q * (scale + 64 * series), j * q + p)
        j -= 1
    end
    expterm = scale
    k = 31
    while k > 0
        expterm = scale + fld((big(GAMMA_LOG_TWO_FIXED) * p) * expterm, (scale * q) * k)
        k -= 1
    end
    e_power = 64
    factor_power = 6
    numerator = (64 * big(GAMMA_INV_E_NUMERATOR)^e_power) * expterm^factor_power
    denominator = big(GAMMA_INV_E_DENOMINATOR)^e_power * scale^factor_power
    return fld(numerator * series, denominator)
end
