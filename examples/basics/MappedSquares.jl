# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

square(x::Int64) = x * x

function squared_pair(x::Int64, y::Int64)
    @requires -100 <= x <= 100 && -100 <= y <= 100
    @ensures result[1] == x * x && result[2] == y * y
    return map(square, (x, y))
end

function square_at(i::Int64)
    @requires 1 <= i <= 3
    @ensures result == i * i
    return map(square, Int64[1, 2, 3])[i]
end
