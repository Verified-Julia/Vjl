# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

struct Frac
    den::Int64
    num::Int64
end
make(n::Int64, d::Int64) = Frac(d, n)

@model Frac Tuple{Int64,Int64}

@library function make(n::Int64, d::Int64)::Frac
    @ensures result == (n, d)
end

function denominator_of(n::Int64, d::Int64)
    @ensures result == n
    return make(n, d).den
end
