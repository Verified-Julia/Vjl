# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

@spec gamma_error_units(n::Int64) = n <= 4 ? 2 : n <= 16 ? 12 : 23

function spouge_gamma_half(n::Int64)
    @requires n in 1:32
    @ensures isfinite(result)
    @ensures 0.0 < result
    @ensures abs(VjlReal(result) - gamma(VjlReal(n) / 2)) <= gamma(VjlReal(n) / 2) * gamma_error_units(n) / 10^14
    x = Float64(n) * 0.5
    base = sqrt(x + 9.0) * 0x1.368b2fc6f960ap-1
    factor = 0x1.39f38a5498fe2p-14
    power = n - 1
    while power > 0
        if power % 2 == 1
            factor *= base
        end
        base *= base
        power ÷= 2
    end
    s = 0x1.40d931ff62706p+1 + 0x1.7bd501d354ba1p+14 / x
    s -= 0x1.077b612213aa8p+16 / (x + 1.0)
    s += 0x1.15acc19051c92p+16 / (x + 2.0)
    s -= 0x1.15ee048e3e8fep+15 / (x + 3.0)
    s += 0x1.0e11e6001ef18p+13 / (x + 4.0)
    s -= 0x1.d1e77a8b2605ep+9 / (x + 5.0)
    s += 0x1.19cad2e7470e0p+5 / (x + 6.0)
    s -= 0x1.0fc235dccf94bp-2 / (x + 7.0)
    s += 0x1.1ac535635ea64p-14 / (x + 8.0)
    return factor * s
end

function spouge_gamma_interval(n::Int64)
    @requires n in 4:31
    @ensures isfinite(result[1])
    @ensures isfinite(result[2])
    @ensures all(x -> result[1] <= gamma(x) <= result[2], closedinterval(VjlReal(n) / 2, VjlReal(n + 1) / 2))
    lower = spouge_gamma_half(n) * 0x1.fffffffffe000p-1
    upper = spouge_gamma_half(n + 1) * 0x1.0000000001000p+0
    return (lower, upper)
end
