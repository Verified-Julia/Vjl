# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

Base.fld(a::Int64, b::Int64) = a - b

function floor_half(a::Int64)
    @requires a == 10
    @ensures result == 5
    return fld(a, 2)
end
