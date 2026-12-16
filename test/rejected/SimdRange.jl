# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function simd_harmonic(n::Int64)
    @requires 1 <= n <= 4
    @ensures result > 0.0
    t = 0.0
    @simd for i in 1:n
        t += 1.0 / Float64(i)
    end
    return t
end
