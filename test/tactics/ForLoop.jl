# Copyright (c) 2026 Kamila Szewczyk, Simon Brandhorst, Tobias Schnieders
# SPDX-License-Identifier: AGPL-3.0-only

function sum_upto(n::Int64)
    @requires 0 <= n <= 1000
    @ensures result == n * (n + 1) ÷ 2
    s = 0
    for i in 1:n
        s += i
    end
    return s
end

function last_or_zero(xs::Vector{Int64})
    @requires length(xs) < typemax(Int64)
    @ensures result == (length(xs) == 0 ? 0 : xs[length(xs)])
    last = 0
    for x in xs
        last = x
    end
    return last
end
