# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function simd_product(v::Vector{Float64})
    @requires length(v) == 4 && v[1] == 1.0e200 && v[2] == 1.0e200
    @ensures !isfinite(result)
    t = 1.0
    @simd for x in v
        t *= x
    end
    return t
end
