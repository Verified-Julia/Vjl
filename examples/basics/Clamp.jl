# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function smaller(a::Int64, b::Int64)
    @ensures result <= a && result <= b && (result == a || result == b)
    return a < b ? a : b
end

function larger(a::Int64, b::Int64)
    @ensures a <= result && b <= result && (result == a || result == b)
    return a < b ? b : a
end

function clamp3(x::Int64, lo::Int64, hi::Int64)
    @requires lo <= hi
    @ensures lo <= result <= hi && (!(lo <= x <= hi) || result == x)
    return smaller(larger(x, lo), hi)
end
